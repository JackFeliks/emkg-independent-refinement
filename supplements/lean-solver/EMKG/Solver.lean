import EMKG.Newton

namespace EMKG

inductive Mode where
  | baseline | double | stop | retry
  deriving BEq, Repr, DecidableEq

def Mode.guarded (m : Mode) : Bool := m == .stop || m == .retry

structure Check where
  guard : JumpReport
  residual : Float
  rms : Float
  target : Float

inductive Flag where
  | numerical | unfiltered | rejected | undecided | nonconvergence
  deriving Repr, BEq, DecidableEq, Inhabited

def Flag.label : Flag → String
  | .numerical => "numerical"
  | .unfiltered => "unfiltered"
  | .rejected => "rejected"
  | .undecided => "undecided"
  | .nonconvergence => "nonconvergence"

abbrev Issue := Flag × String

def domainIssue (name bad : String) : Issue :=
  if bad == "nonfinite" || bad == "domain overflow" || bad == "shape" then
    (.undecided, bad)
  else (.rejected, name ++ "_" ++ bad)

/-- Re-evaluate the *rounded endpoints*; the Newton delta residual is insufficient. -/
def assess (x y : State) (kn kd : Nat) : Except Issue Check := do
  if x.size != y.size || kn == 0 || kd == 0 then throw (.undecided,"pair or k")
  let .ok k := Guard.diagnostic kn kd | throw (.undecided,"pair or k")
  if k ≤ 0 then throw (.undecided,"pair or k")
  let mid := map2 x y fun u v => 0.5*u + 0.5*v
  for (name,z) in #[("x",x),("y",y),("mid",mid)] do
    if let some bad := domain z then throw (domainIssue name bad)
  let f := (field mid false).2.1
  let r := map2 (map2 y x (· - ·)) f fun u v => u - k*v
  let norm := linf r
  let mean := rms r
  let tol := tolerance (x.size/22) k
  if !norm.isFinite || !mean.isFinite || !tol.isFinite then
    throw (.undecided,"unresolved floating arithmetic")
  let guard ← (jump x y kn kd).mapError fun reason => (Flag.undecided,reason)
  return ⟨guard,norm,mean,tol⟩

def Check.accept (c : Check) : Bool :=
  c.residual.isFinite && c.target.isFinite && decide (c.residual ≤ c.target) &&
    c.guard.guard == "within"

def Check.reason (c : Check) : String :=
  if c.residual > c.target then "pair_residual"
  else if c.guard.guard != "within" then "jump" else ""

structure Row where
  N : Nat
  step : Nat
  stats : Stats
  flag : Flag
  reason : String
  check : Option Check := none

/-- This predicate names actual executable tests on an edge. It makes no
claim that the two machine states satisfy the real equation exactly. -/
def CheckedEdge (kn kd : Nat) (x y : State) : Prop :=
  ∃ c, assess x y kn kd = .ok c ∧ c.accept = true

inductive Trace (guarded : Bool) (kn kd : Nat) (seed : State) : Nat → State → Prop
  | start : Trace guarded kn kd seed 0 seed
  | next {i x y} : Trace guarded kn kd seed i x →
    (guarded = true → CheckedEdge kn kd x y) → Trace guarded kn kd seed (i+1) y

/-- Erased Lean evidence tracks accepted transitions, even if a later step fails. -/
structure Prefix (guarded : Bool) (kn kd : Nat) (seed : State) where
  x : State
  steps : Nat
  log : Array Row
  path : Array State
  valid : Trace guarded kn kd seed steps x

structure Trial (guarded : Bool) (kn kd : Nat) (seed : State)
    extends Prefix guarded kn kd seed where
  status : Flag
  reason : String

private def advance {g kn kd seed} (p : Prefix g kn kd seed) (y : State) (row : Row)
    (record : Bool) (h : g = true → CheckedEdge kn kd p.x y) : Prefix g kn kd seed :=
  ⟨y,p.steps+1,p.log.push row, if record then p.path.push y else p.path, .next p.valid h⟩

def attempt (seed : State) (N kn kd : Nat) (g : Bool) (cfg : Config) (record : Bool)
    (k : Float) : Trial g kn kd seed := Id.run do
  let initial : Prefix g kn kd seed := ⟨seed,0,#[],if record then #[seed] else #[],.start⟩
  let mut p := initial
  for i in [:N] do
    let (stats,next) := propose p.x k cfg
    let stop := fun (f : Flag) (reason : String) (check : Option Check) =>
      let endp := if g then { p with log := p.log.push ⟨N,i+1,stats,f,reason,check⟩ } else initial
      Trial.mk endp f reason
    match next with
    | .error msg => return stop (if msg == "internal" then .undecided else .nonconvergence) msg none
    | .ok y =>
      if hg : g = true then
        match ha : assess p.x y kn kd with
        | .error (f,s) => return stop f s none
        | .ok c =>
          if hc : c.accept = true then
            p := advance p y ⟨N,i+1,stats,.numerical,"",some c⟩ record (fun _ => ⟨c,ha,hc⟩)
          else return stop .rejected c.reason (some c)
      else
        if !evaluable y then return stop .nonconvergence "invalid metric or lapse" none
        p := advance p y ⟨N,i+1,stats,.unfiltered,"",none⟩ record (fun h => False.elim (hg h))
  return ⟨p,if g then .numerical else .unfiltered,""⟩

@[noinline] private def runAttempt (seed : State) (N kn kd : Nat) (g : Bool) (cfg : Config)
    (record : Bool) (k : Float) : IO (Trial g kn kd seed) := do
  let t ← IO.asTask (pure (attempt seed N kn kd g cfg record k) : IO _)
  IO.ofExcept t.get

structure Summary where
  N : Nat
  steps : Nat
  status : Flag
  reason : String
  nanos : Nat

structure Result (g : Bool) (tn td : Nat) (seed : State) where
  N : Nat
  final : Trial g tn (td*N) seed
  history : Array Summary

/-- Retry always starts at the given seed. All attempts remain logged.
The final state's proof uses the final grid denominator, never an old prefix. -/
def run (seed : State) (N tn td : Nat) (mode : Mode) (limit := 4) (cap := 18)
    (record := false) : IO (Result mode.guarded tn td seed) := do
  if N == 0 || tn == 0 || td == 0 || limit > 30 || cap > 1000 then
    throw (IO.userError "parameters")
  if let some msg := domain seed then
    let (f,why) := domainIssue "x" msg
    return ⟨N,⟨⟨seed,0,#[],#[],.start⟩,f,if msg == "nonfinite" then "x_nonfinite" else why⟩,#[]⟩
  let mut count := if mode == .double then 2*N else N
  let mut hist := #[]
  let mut rows := #[]
  let budget := if mode == .retry then limit else 0
  for a in [:budget+1] do
    let n := count
    let .ok dt := Guard.diagnostic tn (if mode.guarded then td*n else td)
      | throw (IO.userError "time out of range")
    let k := if mode.guarded then dt else dt / n.toFloat
    if k ≤ 0 || !k.isFinite then throw (IO.userError "step out of range")
    let t ← IO.monoNanosNow
    let trial ← runAttempt seed n tn (td*n) mode.guarded
      {cap := if mode.guarded then cap else 18} record k
    let status := trial.status
    let t' ← IO.monoNanosNow
    if mode.guarded || status == .unfiltered then
      hist := hist.push (Summary.mk n trial.steps status trial.reason (t'-t))
    rows := rows ++ trial.log
    if trial.steps == n || mode != .retry || status == .undecided then
      return ⟨n,{trial with log := rows},hist⟩
    if a == budget then
      return ⟨n,{trial with log := rows, status := .undecided, reason := "retry_budget"},hist⟩
    count := 2*n
  throw (IO.userError "unreachable")

end EMKG
