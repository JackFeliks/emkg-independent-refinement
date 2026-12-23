import EMKG.Files

namespace EMKG

private def decimalValue (s : String) : IO Float := do
  let neg := s.startsWith "-"
  let a := if neg || s.startsWith "+" then (s.drop 1).toString else s
  if ["0","0.0","0."].contains a then return 0
  let (n,d) ← rational a
  let .ok z := Guard.diagnostic n d | throw (IO.userError "unrepresentable input")
  return if neg then -z else z

/-- Standalone unfiltered driver. Same raw stream layout as solver.cpp.
The output is created exclusively. Its first array is the initial derivative. -/
def standalone (args : List String) : IO UInt32 := do
  let [l,n,time,src,dst,tol,repair,refresh] := args
    | throw (IO.userError "L N T input.bin output.bin tol repair refresh")
  let L ← requireNat l
  let N ← requireNat n
  let T ← decimalValue time
  let cfg : Config := {tol := ← decimalValue tol, repair := ← decimalValue repair,
                        refresh := ← requireNat refresh}
  if L < 8 || L > 800000 || N < 1 || T ≤ 0 || cfg.tol ≤ 0 || cfg.refresh < 1 then
    throw (IO.userError "invalid raw parameters")
  let mut x ← readState src L
  if !evaluable x then throw (IO.userError "invalid raw input")
  let stream ← IO.FS.Handle.mk dst .writeNew
  let (_,f,_) := field x false cfg.repair
  if !(linf f).isFinite then throw (IO.userError "invalid initial field")
  stream.write (encode f)
  stream.write (encode x)
  IO.println "step,iterations,factors,residual,tolerance,last_correction,mid_H_per_site"
  for i in [:N] do
    let (a,y) := propose x (T/N.toFloat) cfg
    match y with
    | .error msg => throw (IO.userError s!"{msg} at step {i+1}")
    | .ok z =>
      if !evaluable z then throw (IO.userError "invalid metric or lapse")
      stream.write (encode z)
      let floats := [a.delta,a.target,a.correction,a.midH].map fun v => (number v).compress
      IO.println (String.intercalate "," ([toString (i+1),toString a.iterations,toString a.factors] ++ floats))
      x := z
  stream.flush
  return 0

end EMKG
