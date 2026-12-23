import EMKG.Field

/-! Fixed-denominator interval replay for the midpoint equation.
Every bound is an integer multiple of 2⁻¹²⁸. Neither floating-point
transcendentals nor the floating-point reverse pass produce any bound.
See notes/enclose.md for the analytic estimates and trust boundary. -/
namespace EMKG

def dyadicScale : Nat := 2^128

structure DyadicBounds where
  lo : Int
  hi : Int
  deriving Repr, Inhabited

structure StepEnclosure where
  energy : DyadicBounds
  field : Array DyadicBounds
  residual : Array DyadicBounds
  norm : DyadicBounds
  tolerance : DyadicBounds
  verdict : String
  deriving Repr, Inhabited

namespace Enclose

private abbrev I := DyadicBounds
private def D : Int := dyadicScale
private def whole (k : Int) : I := ⟨k*D,k*D⟩
private def zero := whole 0
private def one := whole 1

-- The denominator of every ediv in this module is strictly positive.
private def ceilDiv (n d : Int) := -((-n) / d)
private def over (x : I) (d : Int) : I := ⟨x.lo / d, ceilDiv x.hi d⟩
private def rat (n d : Int) : I := over (whole n) d
private def timesInt (k : Int) (x : I) : I :=
  if k ≥ 0 then ⟨k*x.lo,k*x.hi⟩ else ⟨k*x.hi,k*x.lo⟩
private instance : Add I := ⟨fun x y => ⟨x.lo+y.lo,x.hi+y.hi⟩⟩
private instance : Neg I := ⟨fun x => ⟨-x.hi,-x.lo⟩⟩
private instance : Sub I := ⟨fun x y => x + (-y)⟩
private def product (x y : I) : I :=
  let a := x.lo*y.lo
  let b := x.lo*y.hi
  let c := x.hi*y.lo
  let d := x.hi*y.hi
  over ⟨min (min a b) (min c d), max (max a b) (max c d)⟩ D
private instance : Mul I := ⟨product⟩

private def magnitude (x : I) : I :=
  ⟨max 0 (max x.lo (-x.hi)), max (-x.lo) x.hi⟩

/-- Decode binary64 bits directly, including subnormals. Endpoints finer
than 2⁻¹²⁸ are enclosed by two adjacent fixed-point numbers. -/
def decode (x : Float) : Except String DyadicBounds := do
  let bits := x.toBits
  let e := ((bits >>> 52) &&& 2047).toNat
  if e == 2047 then throw "nonfinite"
  let f := (bits &&& 0xfffffffffffff).toNat
  let significand := if e == 0 then f else 2^52+f
  let m := if bits >>> 63 == 0 then (significand : Int) else -(significand : Int)
  let a := max 1 e
  if a ≥ 947 then
    let u := m * 2^(a-947)
    return ⟨u,u⟩
  return over ⟨m,m⟩ (2^(947-a))

private def reciprocal (a : I) : Except String I := do
  if a.lo ≤ 0 then throw "nonpositive denominator"
  return ⟨D*D / a.hi, ceilDiv (D*D) a.lo⟩

private def floorRoot (n : Nat) : Except String Nat := do
  let mut q := 2^(n.log2/2 + 1)
  for _ in [:64] do
    if q*q ≤ n then
      if n < (q+1)*(q+1) then return q
      throw "invalid integer root"
    q := (q + n/q)/2
  throw "integer root iteration cap"

private def root (a : I) : Except String I := do
  if a.lo ≤ 0 then throw "nonpositive radicand"
  let l ← floorRoot (a.lo.toNat * dyadicScale)
  let n := a.hi.toNat * dyadicScale
  let u ← floorRoot n
  return ⟨l,if u*u == n then u else u+1⟩

-- Use an even number of terms and the first omitted positive term.
private def atanUnit (d terms : Nat) : I := Id.run do
  let mut total := zero
  for i in [:terms] do
    let t := rat 1 ((2*i+1)*d^(2*i+1) : Nat)
    total := if i%2 == 0 then total+t else total-t
  let rem := rat 1 ((2*terms+1)*d^(2*terms+1) : Nat)
  return ⟨total.lo,total.hi+rem.hi⟩

def piBounds : DyadicBounds := timesInt 16 (atanUnit 5 32) - timesInt 4 (atanUnit 239 10)

private def remainderValid : Bool := Id.run do
  let mut fac := 1
  for k in [1:66] do fac := fac*k
  return decide (4^65 * dyadicScale < fac)

/-- Evaluate both Taylor polynomials through degree 64. After subtracting
an integer number of turns, check the domain needed for the remainder. -/
def trig (a : DyadicBounds) : Except String (DyadicBounds × DyadicBounds) := do
  if !remainderValid then throw "Taylor bound"
  let tau := timesInt 2 piBounds
  let mid := (tau.lo+tau.hi)/2
  if mid ≤ 0 then throw "pi bound"
  let turns := (a.lo+a.hi+mid)/(2*mid)
  let z := a - timesInt turns tau
  if (magnitude z).hi > 4*D then throw "unresolved angle reduction"
  let t := z*z
  let mut s := one
  let mut c := one
  for i in [:32] do
    let j : Int := (64-2*i : Nat)
    c := one - over (t*c) (j*(j-1))
    if j > 2 then s := one - over (t*s) ((j-1)*(j-2))
  let err : I := ⟨-1,1⟩
  return (z*s + err, c + err)

private def program (h : I) (repair : Int) : Except String (Array I) := do
  let inv ← reciprocal h
  let flux := over (inv*inv) 2
  let (_,out,nodes) := Site.graph
  if nodes.size ≤ 45 || out ≥ nodes.size then throw "tape output"
  let mut constants := Array.replicate 45 zero
  for p in [45:nodes.size] do
    let n := nodes[p]!
    if n.i ≥ p || n.j ≥ p then throw "tape order"
    let k ← match n.factor with
      | .fixed => decode n.k
      | .centered => pure (over inv 2)
      | .phase right => pure (timesInt (if right then 2 else -2) h)
      | .inverseStep right => pure (if right then inv else -inv)
      | .flux => pure flux
      | .repair => pure (whole repair)
    constants := constants.push k
  return constants

private structure Entry where
  v : I
  a : I := zero
  b : I := zero
  deriving Inhabited

private def operation (op : Site.Op) (x y k : I) : Except String Entry := do
  match op with
  | .plus => return ⟨x+y,one,one⟩
  | .minus => return ⟨x-y,one,-one⟩
  | .times => return ⟨x*y,y,x⟩
  | .scale => return ⟨k*x,k,zero⟩
  | .inv =>
    let v ← reciprocal x
    return ⟨v,-(v*v),zero⟩
  | .root =>
    let v ← root x
    return ⟨v,over (← reciprocal v) 2,zero⟩
  | .sin =>
    let (s,c) ← trig x
    return ⟨s,c,zero⟩
  | .cos =>
    let (s,c) ← trig x
    return ⟨c,-s,zero⟩

private def evaluate (mid scales : Array I) : Except String (I × Array I) := do
  let (keys,out,nodes) := Site.graph
  let L := mid.size/22
  if keys.size != 44 || scales.size != nodes.size then throw "tape length"
  for (side,col) in keys do
    if side ≥ 3 || col ≥ 22 then throw "tape leaf"
  let mut H := zero
  let mut f := Array.replicate mid.size zero
  for i in [:L] do
    let nb := #[(i+L-1)%L,i,(i+1)%L]
    let mut t : Array Entry := (Array.emptyWithCapacity nodes.size).push {v := zero}
    for (side,col) in keys do
      t := t.push {v := mid[nb[side]!*22+col]!}
    for p in [45:nodes.size] do
      let n := nodes[p]!
      t := t.push (← operation n.op t[n.i]!.v t[n.j]!.v scales[p]!)
    H := H + t[out]!.v
    let mut bar := (Array.replicate nodes.size zero).set! out one
    for s in [:nodes.size-45] do
      let p := nodes.size-1-s
      let n := nodes[p]!
      let z := bar[p]!
      if n.i != 0 then bar := bar.set! n.i (bar[n.i]! + t[p]!.a*z)
      if n.j != 0 then bar := bar.set! n.j (bar[n.j]! + t[p]!.b*z)
    for c in [:keys.size] do
      let (side,col) := keys[c]!
      let idx := nb[side]!*22+(col+11)%22
      let u := if col%11 == 3 then over bar[c+1]! 2 else bar[c+1]!
      f := f.set! idx (if col < 11 then f[idx]! - u else f[idx]! + u)
  return (H,f)

private def domain (x : Array I) (name : String) : Except String Unit := do
  for i in [0:x.size:22] do
    let a := x[i]!
    let b := x[i+1]!
    let c := x[i+2]!
    let d := x[i+3]!
    let lapse := x[i+4]!
    let u := x[i+5]!
    let v := x[i+6]!
    if min (min a.lo c.lo) (a*b-d*d).lo ≤ 0 then throw (name ++ " metric")
    if lapse.lo ≤ 0 then throw (name ++ " lapse")
    let margin := lapse*lapse - (a*u*u + timesInt 2 (d*u*v) + b*v*v)
    if margin.lo ≤ 0 then throw (name ++ " timelike")

def run (x y : FloatArray) (kn kd : Nat) (repair : Int) : Except String StepEnclosure := do
  if x.size != y.size || x.size%22 != 0 || x.size < 176 || x.size > 800000*22 then
    throw "shape"
  if kn == 0 || kd == 0 then throw "nonpositive step"
  let mut a := #[]
  let mut b := #[]
  let mut mid := #[]
  for i in [:x.size] do
    let s ← decode x[i]!
    let t ← decode y[i]!
    a := a.push s
    b := b.push t
    mid := mid.push (over (s+t) 2)
  domain a "x"
  domain b "y"
  domain mid "midpoint"
  let h := over (timesInt 2 piBounds) (x.size/22 : Nat)
  let k := rat kn kd
  let (H,f) ← evaluate mid (← program h repair)
  let mut residual := Array.emptyWithCapacity x.size
  let mut norm := zero
  for j in [:x.size] do
    let r := b[j]! - a[j]! - k*f[j]!
    residual := residual.push r
    let u := magnitude r
    norm := ⟨max norm.lo u.lo, max norm.hi u.hi⟩
  let tol := rat 3 (10^14) + rat 8 (2^52) * (one + k*(← reciprocal (h*h)))
  let verdict := if norm.hi ≤ tol.lo then "within" else
    if norm.lo > tol.hi then "above" else "unresolved"
  return ⟨H,f,residual,norm,tol,verdict⟩

end Enclose

/-- Enclose H, f, and y − x − (kn/kd) f((x+y)/2) in exact-real arithmetic.
Assumes the tagged physical chart and a positive rational step. -/
def encloseStep (x y : FloatArray) (kn kd : Nat) (repair : Int := 1) :
    Except String StepEnclosure := Enclose.run x y kn kd repair

end EMKG

namespace EMKG

/-- All numeric fields use the same denominator dyadicScale.
A true localUnique flag concerns only this endpoint box with x held fixed.
The separate guardWithin flag concerns every point of the box. -/
structure ContractionReport where
  radius : DyadicBounds
  residualNorm : DyadicBounds
  derivativeUpper : Int
  contractionUpper : Int
  imageUpper : Int
  jumpSqUpper : Int
  jumpSqBudgetLower : Int
  localUnique : Bool
  guardWithin : Bool
  deriving Repr, Inhabited

namespace Enclose

private structure Tangent where
  v : I
  -- Changes of the two first partial derivatives in an arbitrary direction.
  a : I := zero
  b : I := zero
  deriving Inhabited

/-- Differentiate the two first partials analytically. The only nonlinear
binary operation is multiplication, with mixed partial equal to one. -/
private def partialChanges (op : Site.Op) (v dx dy : I) : Except String (I × I) := do
  match op with
  | .plus | .minus | .scale => return (zero,zero)
  | .times => return (dy,dx)
  | .sin | .cos => return (-(v*dx),zero)
  | .inv => return (timesInt 2 (v*v*v*dx),zero)
  | .root =>
    let iv ← reciprocal v
    return (-(over (iv*iv*iv*dx) 4),zero)

/-- For every midpoint in the given box and every direction |w_i| ≤ weights_i,
bound DF(mid) w componentwise. The 44 simultaneous tangent entries are independent
intervals. Dependencies discarded in the product and sum rules can only
widen the enclosure. The k/2 factor belongs to the endpoint map below. -/
private def directional (mid scales : Array I) (weights : Array Nat) : Except String (Array I) := do
  let (keys,out,nodes) := Site.graph
  let L := mid.size/22
  if keys.size != 44 || scales.size != nodes.size then throw "tape length"
  let mut df := Array.replicate mid.size zero
  for i in [:L] do
    let nb := #[(i+L-1)%L,i,(i+1)%L]
    let mut t : Array Entry := (Array.emptyWithCapacity nodes.size).push {v := zero}
    let mut dot : Array Tangent := (Array.emptyWithCapacity nodes.size).push {v := zero}
    for (side,col) in keys do
      if side ≥ 3 || col ≥ 22 then throw "tape leaf"
      t := t.push {v := mid[nb[side]!*22+col]!}
      let w : Int := weights[nb[side]!*22+col]!
      dot := dot.push {v := ⟨-w,w⟩}
    for p in [45:nodes.size] do
      let n := nodes[p]!
      let e ← operation n.op t[n.i]!.v t[n.j]!.v scales[p]!
      let dx := dot[n.i]!.v
      let dy := dot[n.j]!.v
      let (da,db) ← partialChanges n.op e.v dx dy
      t := t.push e
      dot := dot.push ⟨e.a*dx+e.b*dy,da,db⟩
    let mut bar := (Array.replicate nodes.size zero).set! out one
    let mut dual := Array.replicate nodes.size zero
    for s in [:nodes.size-45] do
      let p := nodes.size-1-s
      let n := nodes[p]!
      let z := bar[p]!
      let dz := dual[p]!
      if n.i != 0 then
        bar := bar.set! n.i (bar[n.i]! + t[p]!.a*z)
        dual := dual.set! n.i (dual[n.i]! + t[p]!.a*dz + dot[p]!.a*z)
      if n.j != 0 then
        bar := bar.set! n.j (bar[n.j]! + t[p]!.b*z)
        dual := dual.set! n.j (dual[n.j]! + t[p]!.b*dz + dot[p]!.b*z)
    for c in [:keys.size] do
      let (side,col) := keys[c]!
      let idx := nb[side]!*22+(col+11)%22
      let u := if col%11 == 3 then over dual[c+1]! 2 else dual[c+1]!
      df := df.set! idx (if col < 11 then df[idx]! - u else df[idx]! + u)
  return df

private def derivativeBound (mid scales : Array I) : Except String Int := do
  let df ← directional mid scales (Array.replicate mid.size dyadicScale)
  let mut K := 0
  for v in df do K := max K (magnitude v).hi
  return K

private def contract (x y : FloatArray) (kn kd rn rd : Nat) (repair : Int) :
    Except String ContractionReport := do
  if rn == 0 || rd == 0 then throw "nonpositive radius"
  let point ← encloseStep x y kn kd repair
  let R := rat rn rd
  let k := rat kn kd
  let h := over (timesInt 2 piBounds) (x.size/22 : Nat)
  let mut box := Array.emptyWithCapacity y.size
  let mut mid := Array.emptyWithCapacity x.size
  let mut delta := 0
  for i in [:x.size] do
    let a ← decode x[i]!
    let b := (← decode y[i]!) + (⟨-R.hi,R.hi⟩ : I)
    box := box.push b
    mid := mid.push (over (a+b) 2)
    delta := max delta (magnitude (b-a)).hi
  domain box "endpoint box"
  domain mid "midpoint box"
  let K ← derivativeBound mid (← program h repair)
  let q := over (k * (⟨0,K⟩ : I)) 2
  let image := point.norm + q*R
  -- A seven-slot Frobenius norm has eight scalar weights including xy.
  -- Each centered difference is at most delta/h, each rough difference
  -- at most 2*delta/h. The scalar and curl differences have the latter bound.
  let d : I := ⟨0,delta⟩
  let sq := d*d
  let jump := max (8*sq.hi) (32*(sq*(← reciprocal (h*h))).hi)
  let budget := (← root h) + k
  let unique := decide (q.hi < D ∧ image.hi < R.lo)
  return ⟨R,point.norm,K,q.hi,image.hi,jump,budget.lo,unique,decide (jump ≤ budget.lo)⟩

end Enclose

/-- Local contraction and chart test for the exact-real midpoint map,
with fixed binary64 x, rational k and a closed sup-norm box around y. -/
def contractStep (x y : FloatArray) (kn kd : Nat)
    (radiusNum : Nat := 1) (radiusDen : Nat := 10000000000) (repair : Int := 1) :
    Except String ContractionReport :=
  Enclose.contract x y kn kd radiusNum radiusDen repair

end EMKG

namespace EMKG.Enclose

/-- All entries are integers in units 2^-128, except the iteration count.
For each coordinate, base + tangent ≤ image < radii is required.
The last two quantities bound the square of the jump and of the budget. -/
structure Tube where
  radii : Array Nat
  base : Array Nat
  tangent : Array Nat
  image : Array Nat
  jumpSq : Int
  budgetSq : Int
  iterations : Nat

def Tube.passes (a : Tube) : Bool :=
  a.jumpSq ≤ a.budgetSq && a.radii.size > 0 &&
  a.image.size == a.radii.size && a.base.size == a.radii.size &&
  a.tangent.size == a.radii.size &&
  (Array.range a.radii.size).all fun i =>
    a.base[i]! + a.tangent[i]! == a.image[i]! && a.image[i]! < a.radii[i]!

/-- Tighter seven-slot bound. Neighbor differences are taken *before*
the absolute values, so a nearly constant increment is inexpensive. -/
private def sharpJump (xx yy : Array I) (h : I) : Except String Int := do
  let L := xx.size/22
  let mut direct := 0
  let mut diff := 0
  let square := fun (x : I) => let m := (magnitude x).hi; m*m
  for i in [:L] do
    let d := fun (t j : Nat) => yy[22*t+j]! - xx[22*t+j]!
    let a := (i+L-1)%L
    let b := (i+1)%L
    let mut X := 0
    let mut P := 0
    let mut Y := 0
    let mut Z := 0
    for j in [:7] do
      let w : Int := if j == 3 then 2 else 1
      X := X + w*square (d i j)
      P := P + w*square (d i (j+11))
      Y := Y + w*square (d b j - d a j)
      Z := Z + w*square (d b j + d a j - timesInt 2 (d i j))
    direct := max direct (max X P)
    diff := max diff (max Y Z)
    for j in [7:11] do
      direct := max direct (max (square (d i j)) (square (d i (j+11))))
    for j in [8:11] do
      diff := max diff (4*square (d b j - d i j))
  if h.lo ≤ 0 then throw "nonpositive mesh"
  return max (ceilDiv direct D) (ceilDiv (diff*D) (4*h.lo*h.lo))

/-- Carry the full componentwise input error through one midpoint step.
The bound uses T_x(y) = x+k f((x+y)/2). The same directional box
bounds changes along the joint input/output segment and the Lipschitz
constant for fixed x in the norm weighted by the proposed output radii. -/
def propagate (x y : FloatArray) (incoming : Array Nat) (kn kd : Nat)
    (limit := 24) (wide := false) : Except String {a : Tube // a.passes = true} := do
  if incoming.size != x.size then throw "incoming shape"
  let point ← encloseStep x y kn kd
  let h := over (timesInt 2 piBounds) (x.size/22 : Nat)
  let k := rat kn kd
  let scales ← program h 1
  let budget := (← root h) + k
  let mut xx := #[]
  let mut yy := #[]
  let mut base := #[]
  let mut rad := #[]
  for i in [:x.size] do
    let e : Int := incoming[i]!
    xx := xx.push ((← decode x[i]!) + (⟨-e,e⟩ : I))
    yy := yy.push (← decode y[i]!)
    let b := incoming[i]! + (magnitude point.residual[i]!).hi.toNat
    base := base.push b
    -- Optional predictor. This changes the search, never the acceptance predicate.
    rad := rad.push (if wide then (23*b)/10 + 1 else b + b/10 + 1)
  domain xx "input box"
  for iter in [:limit] do
    let mut box := #[]
    let mut mid := #[]
    let mut weights := #[]
    let mut delta := 0
    for i in [:x.size] do
      let r : Int := rad[i]!
      let b := yy[i]! + (⟨-r,r⟩ : I)
      box := box.push b
      mid := mid.push (over (xx[i]!+b) 2)
      weights := weights.push (incoming[i]! + rad[i]!)
      delta := max delta (magnitude (b-xx[i]!)).hi
    domain box "endpoint box"
    domain mid "midpoint box"
    let d : I := ⟨0,delta⟩
    let sq := d*d
    let jump := max (8*sq.hi) (32*(sq*(← reciprocal (h*h))).hi)
    let jump ← if jump > budget.lo then sharpJump xx box h else pure jump
    if jump > budget.lo then throw "box jump bound"
    let df ← directional mid scales weights
    let tangent := df.map fun v => (over (k * magnitude v) 2).hi.toNat
    let mut image := #[]
    for i in [:x.size] do image := image.push (base[i]! + tangent[i]!)
    let trial : Tube := ⟨rad,base,tangent,image,jump,budget.lo,iter+1⟩
    if ok : trial.passes = true then return ⟨trial,ok⟩
    for i in [:x.size] do
      if wide then
        rad := rad.set! i (max rad[i]! (image[i]! + image[i]! / 20 + 1))
      else if image[i]! ≥ rad[i]! then
        rad := rad.set! i (image[i]! + tangent[i]! / 3 + image[i]! / 100 + 1)
  throw "no strict componentwise inclusion"

end EMKG.Enclose

namespace EMKG.Enclose

/-- Enclose the mathematical raised-sine seed, including the exact backward
edge difference in the Gauss projection. Caller supplies a floating centre. -/
def seedWidths (x : FloatArray) : Except String (Array Nat) := do
  let L := x.size / 22
  if L < 8 || x.size != 22*L then throw "invalid seed shape"
  let h := over (timesInt 2 piBounds) (L : Int)
  let inv ← reciprocal h
  let (sHalf,_) ← trig (over h 2)
  let mut widths := #[]
  for i in [:L] do
    let theta := timesInt i h
    let (s,c) ← trig theta
    let b := one+s
    let (e,_) ← trig (theta + over h 2)
    let xy := -(over (b*b) 2)
    let yy := over (whole 12 + timesInt 20 (b*b) + timesInt 5 (c*c)) 16 + xy*xy
    let p := -(c * sHalf * inv)
    let row := #[one,one,one,zero,one,zero,zero,zero,b,one,zero,
      one,yy,yy,xy,zero,zero,zero,one+e,zero,one,p]
    for j in [:22] do
      let z ← decode x[22*i+j]!
      widths := widths.push (magnitude (row[j]! - z)).hi.toNat
  return widths

end EMKG.Enclose
