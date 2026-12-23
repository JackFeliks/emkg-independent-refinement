import EMKG.Enclose
import EMKG.Files
import EMKG.Solver

namespace EMKG
open Lean

def enclosureJson (a : Enclose.Tube) (i : Nat) : Json :=
  Json.mkObj [("step",toJson i),("radii",toJson a.radii),("base",toJson a.base),
    ("tangent",toJson a.tangent),("image",toJson a.image),("jump_sq",toJson a.jumpSq),
    ("budget_sq",toJson a.budgetSq),("iterations",toJson a.iterations),
    ("denominator",toJson dyadicScale)]

/-- Validate before advancing. The default seed encloses the projected analytic datum.
For --input, the supplied binary64 state is interpreted exactly. -/
def validate (seed : State) (N tn td cap : Nat) (out path : Option String) (analytic : Bool) (wide := false) : IO UInt32 := do
  let .ok k := Guard.diagnostic tn (td*N) | throw (IO.userError "step out of range")
  if k ≤ 0 || cap > 1000 then throw (IO.userError "parameters")
  let failed := fun i reason => do
    IO.println (Json.mkObj [("status",toJson "unresolved"),("step",toJson (i : Nat)),
      ("reason",toJson (reason : String))]).compress
    pure (2 : UInt32)
  if let some bad := domain seed then return ← failed 0 bad
  let mut x := seed
  let initial ← if analytic then
      match Enclose.seedWidths x with
      | .ok r => pure r
      | .error msg => throw (IO.userError msg)
    else pure (Array.replicate x.size 0)
  let mut widths := initial
  let mut history := #[seed]
  for i in [:N] do
    let (_,y) := propose x k {cap}
    match y with
    | .error msg => return ← failed (i+1) msg
    | .ok y =>
      match assess x y tn (td*N) with
      | .error (_,msg) => return ← failed (i+1) msg
      | .ok c =>
        if !c.accept then return ← failed (i+1) c.reason
      match Enclose.propagate x y widths tn (td*N) 24 wide with
      | .error msg => return ← failed (i+1) msg
      | .ok a =>
        IO.println (enclosureJson a.val (i+1)).compress
        (← IO.getStdout).flush
        widths := a.val.image
        x := y
        if path.isSome then history := history.push x
  if let some p := path then writeStates p history (x.size/22) true
  if let some p := out then writeStates p #[x] (x.size/22) false
  IO.println (Json.mkObj [("status",toJson "included"),("steps",toJson N),
    ("seed",toJson (if analytic then "projected" else "binary64")),("incoming",toJson initial),("wide",toJson wide),("k_num",toJson tn),("k_den",toJson (td*N))]).compress
  return 0
end EMKG
