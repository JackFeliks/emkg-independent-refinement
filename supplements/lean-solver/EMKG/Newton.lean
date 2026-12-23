import EMKG.Band
import EMKG.Field
import EMKG.Guard

namespace EMKG

abbrev State := FloatArray

def mesh (L : Nat) : Float := Float.ofBits 0x401921fb54442d18 / L.toFloat

/-- x-dependent z-even datum. Projection changes only the imaginary scalar momentum. -/
def start (L : Nat) (project := true) : State := Id.run do
  let h := mesh L
  let mut y := FloatArray.emptyWithCapacity (22*L)
  for i in [:L] do
    let x := h * i.toFloat
    let b := 1 + x.sin
    let d := x.cos
    let t := -0.5 * (b*b)
    let ρ := 0.5 * (b*b + 1 + 0.25*(d*d) + 1 + d*d + 4*(b*b))
    let p := 0.25 + 0.5*ρ + t*t
    for z in #[1.0,1,1,0,1,0,0,0,b,1,0,1,p,p,t,0,0,0,1+(x+0.5*h).sin,0,1,-0.5*d] do
      y := y.push z
  if project then
    for i in [:L] do
      let v := -0.5 * (y[22*i+18]! - y[22*((i+L-1)%L)+18]!) / h
      y := y.set! (22*i+21) v
  return y

def tolerance (L : Nat) (k : Float) (tol : Float := 3e-14) : Float :=
  let h := mesh L
  tol + 8 * (Float.ofBits 0x3cb0000000000000) * (1+k/(h*h))

def zeros (size : Nat) : State := Id.run do
  let mut a := FloatArray.emptyWithCapacity size
  for _ in [:size] do a := a.push 0
  return a

@[inline] def map2 (a b : State) (f : Float → Float → Float) : State := Id.run do
  let mut z := FloatArray.emptyWithCapacity a.size
  for i in [:a.size] do z := z.push (f a[i]! b[i]!)
  return z

def linf (x : State) : Float := Id.run do
  let mut a := 0.0
  for i in [:x.size] do
    let v := x[i]!.abs
    if !v.isFinite then return v
    if v > a then a := v
  return a

def rms (x : State) : Float := Id.run do
  let mut a := 0.0
  for i in [:x.size] do a := a + x[i]!*x[i]!
  return (a / x.size.toFloat).sqrt

/-- Newton only needs an evaluable site. The stricter chart applies to accepted pairs. -/
def evaluable (x : State) : Bool := Id.run do
  if !Guard.validSize x.size || !(linf x).isFinite then return false
  for i in [0:x.size:22] do
    if !(x[i]! > 0 && x[i+1]! * x[i]! > x[i+3]! * x[i+3]! &&
        x[i+2]! > 0 && x[i+4]! > 0) then return false
  return true

structure Stats where
  iterations : Nat := 0
  factors : Nat := 0
  delta : Float := 0
  target : Float := 0
  correction : Float := 0
  midH : Float := 0
  deriving Inhabited

structure Config where
  cap : Nat := 18
  refresh : Nat := 4
  repair : Float := 1
  tol : Float := 3e-14

/-- Delta form of Newton. The Jacobian is reused unless the residual stalls. -/
def propose (x : State) (k : Float) (cfg : Config := {}) : Stats × Except String State := Id.run do
  let L := x.size / 22
  let target := tolerance L k cfg.tol
  let mut stats : Stats := {}
  let failed := "Newton_domain_or_linear_solve"
  if cfg.cap > 1000 || cfg.refresh == 0 || !k.isFinite || k ≤ 0 || !target.isFinite ||
    !cfg.repair.isFinite || cfg.tol ≤ 0 || !evaluable x then return (stats, .error "internal")
  let mut lu : Option BandLU := none
  let mut nLU := 0
  let mut prev := 1e300
  let mut delta := 0.0
  let mut step := zeros x.size
  for i in [:cfg.cap+1] do
    let mid := map2 x step fun a b => a + 0.5*b
    if !evaluable mid then return (stats,.error failed)
    let refresh := i % cfg.refresh == 0
    let (H,f,J) := field mid refresh cfg.repair
    let dx := map2 f step fun a b => k*a - b
    let res := linf dx
    if !res.isFinite || !H.isFinite then return (stats,.error failed)
    stats := ⟨i,nLU,res,target,delta,H / L.toFloat⟩
    if res ≤ target && i ≥ 1 then return (stats,.ok (map2 x step (· + ·)))
    if i == cfg.cap then break
    if refresh || res > prev*0.8 then
      let a := if refresh then J else (field mid true cfg.repair).2.2
      let .ok b := factor L a k | return (stats,.error failed)
      lu := some b
      nLU := nLU+1
    let some b := lu | return (stats,.error "internal")
    let .ok corr := solve b dx | return (stats,.error failed)
    delta := linf corr
    if !delta.isFinite then return (stats,.error failed)
    step := map2 step corr (· + ·)
    prev := res
  return (stats,.error "iteration_cap")

end EMKG
