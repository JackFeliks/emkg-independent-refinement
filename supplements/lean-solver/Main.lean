import EMKG.PanicPolicy
import EMKG.Standalone
import EMKG.Validate
import EMKG.Boxes
import EMKG.Enclose
import EMKG.Files
import EMKG.Solver

open Lean EMKG

private def fields (c : Check) : List (String × Json) :=
  [("guard",toJson c.guard.guard),("dominant",toJson c.guard.dominant),
   ("jump",number c.guard.jump),("ratio",number c.guard.ratio),
   ("pair_residual",number c.residual),("pair_rms",number c.rms),("tolerance",number c.target)] ++
   Guard.labels.toList.zip (c.guard.slots.map number).toList

private def rowJson (r : Row) : Json :=
  let s := r.stats
  Json.mkObj <| [("N",toJson r.N),("step",toJson r.step),("status",toJson r.flag.label),
    ("reason",toJson r.reason),("iterations",toJson s.iterations),("factors",toJson s.factors),
    ("delta_residual",number s.delta),("last_correction",number s.correction),
    ("mid_H",number s.midH)] ++ match r.check with
    | some c => fields c
    | none => [("tolerance",number s.target)]

private def resultJson {g tn td seed} (r : Result g tn td seed) : Json :=
  Json.mkObj [("N",toJson r.N),("steps",toJson r.final.steps),
    ("reason",toJson r.final.reason),("status",toJson r.final.status.label),
    ("log",.arr (r.final.log.map rowJson)),("attempts",.arr (r.history.map fun t =>
      Json.mkObj [("N",toJson t.N),("steps",toJson t.steps),("status",toJson t.status.label),
      ("reason",toJson t.reason),("seconds",.num ⟨t.nanos,9⟩)]))]

private def options (args : List String) : IO (List (String × String)) := do
  match args with
  | [] => return []
  | k::v::xs =>
    if !["--input","--out","--path","--limit","--cap","--T","--pair","--seed","--radius","--radii"].contains k then
      throw (IO.userError ("unknown option " ++ k))
    let rest ← options xs
    if (rest.lookup k).isSome then throw (IO.userError ("duplicate option " ++ k))
    return (k,v)::rest
  | _ => throw (IO.userError "option missing value")

private def help :=
 "emkg (baseline|double|stop|retry|assess|enclose|contract|validate|validate-wide|box|seed) L N [--input state.npy] [--T 0.04] [--limit 4] [--cap 18] [--out final.npy] [--path path.npy] [--seed seed.npy] [--pair y.npy] [--radii widths.npy] [--radius 1e-10]"

def main (args : List String) : IO UInt32 := do
  EMKG.enablePanicExit
  if args.length == 8 && (args.head?.getD "").toNat?.isSome then return ← standalone args
  if args == ["--help"] then IO.println help; return 0
  let m::ls::ns::rest := args | throw (IO.userError help)
  let opts ← options rest
  let l ← requireNat ls
  let n ← requireNat ns
  if l < 8 || l > 800000 || n == 0 then throw (IO.userError "8 ≤ L ≤ 800000 and N ≥ 1 required")
  let cap ← requireNat ((opts.lookup "--cap").getD "18")
  let limit ← requireNat ((opts.lookup "--limit").getD "4")
  let (tn,td) ← rational ((opts.lookup "--T").getD "0.04")
  let seed ← match opts.lookup "--input" with
    | some file => readState file l
    | none => pure (start l)
  if let some file := opts.lookup "--seed" then writeStates file #[seed] l false
  if m == "seed" then
    let some file := opts.lookup "--out" | throw (IO.userError "seed requires --out")
    writeStates file #[seed] l false
    return 0
  if m == "validate" || m == "validate-wide" then
    return ← validate seed n tn td cap (opts.lookup "--out") (opts.lookup "--path")
      (opts.lookup "--input").isNone (m == "validate-wide")
  if m == "box" then
    let some file := opts.lookup "--pair" | throw (IO.userError "box requires --pair centre")
    let some width := opts.lookup "--radii" | throw (IO.userError "box requires --radii")
    let c ← readState file l
    let r ← readState width l
    match maxFraction seed c r with
    | .error msg =>
      IO.println (Json.mkObj [("status",toJson "failed"),("reason",toJson msg)]).compress
      return 2
    | .ok (num,den,i) =>
      IO.println (Json.mkObj [("status",toJson "inside"),("peak",toJson i),
          ("num",toJson num),("den",toJson den),("checked",toJson seed.size)]).compress
      return 0
  if m == "contract" then
    let some file := opts.lookup "--pair" | throw (IO.userError "contract requires --pair")
    let (a,b) ← rational ((opts.lookup "--radius").getD "1e-10")
    let y ← readState file l
    match contractStep seed y tn (td*n) a b with
    | .error msg =>
      IO.println (Json.mkObj [("status",toJson "unresolved"),("reason",toJson msg)]).compress
      return 2
    | .ok r =>
      let bounds := fun (i : DyadicBounds) => toJson #[i.lo,i.hi]
      let ok := r.localUnique && r.guardWithin
      IO.println (Json.mkObj [("residual",bounds r.residualNorm),("denominator",toJson dyadicScale),
          ("q_upper",toJson r.contractionUpper),("image_upper",toJson r.imageUpper),
          ("radius",bounds r.radius),("derivative_upper",toJson r.derivativeUpper),
          ("jump_sq_upper",toJson r.jumpSqUpper),("budget_sq_lower",toJson r.jumpSqBudgetLower),
          ("status",toJson (if ok then "included" else "unresolved")),
          ("local_unique",toJson r.localUnique),("guard_within",toJson r.guardWithin)]).compress
      return if ok then 0 else 2
  if m == "enclose" then
    let some file := opts.lookup "--pair" | throw (IO.userError "enclose requires --pair")
    let y ← readState file l
    match encloseStep seed y tn (td*n) with
    | .error msg =>
      IO.println (Json.mkObj [("status",toJson "unresolved"),("reason",toJson msg)]).compress
      return 2
    | .ok r =>
      let bounds := fun (i : DyadicBounds) => toJson #[i.lo,i.hi]
      let tag := match jump seed y tn (td*n) with
        | .ok j => j.guard
        | .error _ => "unresolved"
      IO.println (Json.mkObj [("residual",bounds r.norm),("denominator",toJson dyadicScale),
          ("energy",bounds r.energy),("tolerance",bounds r.tolerance),
          ("status",toJson r.verdict),("guard",toJson tag)]).compress
      return if r.verdict == "within" && tag == "within" then 0 else 2
  if m == "assess" then
    let some file := opts.lookup "--pair" | throw (IO.userError "assess requires --pair")
    let y ← readState file l
    match assess seed y tn (td*n) with
    | .error (f,s) =>
      IO.println (Json.mkObj [("status",toJson f.label),("reason",toJson s)]).compress
      return 2
    | .ok c =>
      IO.println (Json.mkObj ([("status",toJson (if c.accept then "numerical" else "rejected")),
        ("reason",toJson c.reason)] ++ fields c)).compress
      return if c.accept then 0 else 2
  let mode ← match m with
    | "stop" => pure Mode.stop
    | "baseline" => pure Mode.baseline
    | "retry" => pure Mode.retry
    | "double" => pure Mode.double
    | _ => throw (IO.userError help)
  let r ← EMKG.run seed n tn td mode limit cap (opts.lookup "--path").isSome
  IO.println (resultJson r).compress
  if let some file := opts.lookup "--path" then writeStates file r.final.path l true
  if r.final.status != .numerical && r.final.status != .unfiltered then return 2
  if let some file := opts.lookup "--out" then writeStates file #[r.final.x] l false
  return 0
