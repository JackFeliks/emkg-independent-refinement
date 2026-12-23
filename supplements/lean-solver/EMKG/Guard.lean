import Std

/-! Exact dyadic jump guard for periodic 22-component states, following
EMKG-branch/numerics/guard.py and solver/online.py in review.2.
Only the seven diagnostics, jump, ratio and their argmax use floating point
after decoding. The domain screen separately uses binary64 arithmetic. -/
namespace EMKG

structure JumpReport where
  guard : String
  jump : Float
  ratio : Float
  dominant : String
  slots : Array Float
  deriving Repr, Inhabited

namespace Guard

def labels : Array String :=
  #["gravity_X", "gravity_P", "centered_X", "rough_X",
    "matter_value", "scalar_difference", "raw_curl"]

def validSize (n : Nat) : Bool :=
  n % 22 == 0 && 8 * 22 ≤ n && n ≤ 800000 * 22

/-- A normal binary64 with unsigned significand m and biased exponent e
has magnitude m · 2^(e-1075). Return its exact multiple of 2^(-256). -/
def align (m e : Nat) : Option Nat :=
  if 819 ≤ e then some (m * 2^(e-819))
  else
    let d := 2^(819-e)
    if m % d = 0 then some (m / d) else none

def scaled (x : Float) : Except String Int := do
  let bits := x.toBits
  let e := ((bits >>> 52) &&& 0x7ff).toNat
  let f := (bits &&& 0xfffffffffffff).toNat
  if e == 2047 then throw "nonfinite"
  if e == 0 then
    if f == 0 then return 0
    throw "insufficient dyadic scale"
  let some a := align (2^52 + f) e | throw "insufficient dyadic scale"
  return if bits >>> 63 == 0 then (a : Int) else -(a : Int)

private def delta (x y : FloatArray) (i : Nat) : Except String (Array Int) := do
  let mut u := Array.emptyWithCapacity 22
  for j in [22*i:22*i+22] do
    let a ← scaled x[j]!
    let b ← scaled y[j]!
    u := u.push (b - a)
  return u

/-- The off-diagonal entry represents two matrix entries. -/
@[inline] def frob2 (f : Nat → Int) : Nat :=
  let sq := fun i => (f i).natAbs ^ 2
  sq 0 + sq 1 + sq 2 + 2 * sq 3 + sq 4 + sq 5 + sq 6

/-- Squared integer numerators, before the 1/4 weights on centered and rough.
The forward edges enumerate the periodic neighbors under the spatial maximum. -/
structure Maxima where
  gravityX : Nat := 0
  gravityP : Nat := 0
  centered : Nat := 0
  rough : Nat := 0
  matter : Nat := 0
  scalar : Nat := 0
  curl : Nat := 0
  deriving Repr, Inhabited

def Maxima.visit (s : Maxima) (l u r : Array Int) : Maxima := Id.run do
  let mut m := 0
  for j in [7:11] do
    m := max m (max u[j]!.natAbs u[j+11]!.natAbs)
  let q := max (r[9]! - u[9]!).natAbs (r[10]! - u[10]!).natAbs
  return {
    gravityX := max s.gravityX (frob2 fun j => u[j]!)
    gravityP := max s.gravityP (frob2 fun j => u[j+11]!)
    centered := max s.centered (frob2 fun j => r[j]! - l[j]!)
    rough := max s.rough (frob2 fun j => r[j]! + l[j]! - 2 * u[j]!)
    matter := max s.matter (m^2)
    scalar := max s.scalar (q^2)
    curl := max s.curl ((r[8]! - u[8]!).natAbs ^ 2)
  }

/-- Keep three rows instead of materializing a table of big integers. -/
def maxima (x y : FloatArray) : Except String Maxima := do
  if x.size != y.size || !validSize x.size then throw "shape"
  let n := x.size / 22
  let first ← delta x y 0
  let mut l ← delta x y (n-1)
  let mut u := first
  let mut s : Maxima := {}
  for i in [0:n] do
    let r ← if i+1 == n then pure first else delta x y (i+1)
    s := s.visit l u r
    l := u
    u := r
  return s

def norm2 (n : Nat) (half : Bool := false) : Rat :=
  mkRat n (if half then 2^514 else 2^512)

def Maxima.direct (s : Maxima) : Rat :=
  norm2 (max s.gravityX (max s.gravityP s.matter))

def Maxima.diff (s : Maxima) : Rat :=
  norm2 (max (max s.centered s.rough) (4 * max s.scalar s.curl)) true

private def partialAtan (d terms : Nat) : Rat := Id.run do
  let mut sum := 0
  for i in [0:terms] do
    let term := mkRat 1 ((2*i+1)*d^(2*i+1))
    sum := if i%2 == 0 then sum + term else sum - term
  return sum

/-- Same alternating Machin sums as the archive. -/
def piInterval : Rat × Rat :=
  (16 * partialAtan 5 14 - 4 * partialAtan 239 13,
   16 * partialAtan 5 13 - 4 * partialAtan 239 14)

/-- Exact test for max(direct, diff/h²) ≤ k + √h when h is positive. -/
def fits (direct diff h k : Rat) : Bool :=
  let r := max direct (diff / (h*h)) - k
  decide (r ≤ 0 ∨ r*r ≤ h)

def classify (direct diff lo hi k : Rat) : Except String String :=
  if fits direct diff lo k then .ok "within"
  else if fits direct diff hi k then .error "pi enclosure too wide"
  else .ok "above"

/-- Nearest-even binary64 for nonnegative rational diagnostics. The 53-bit
significand is rounded once using the exact remainder before scaling. -/
def diagnostic (n d : Nat) : Except String Float := do
  if d == 0 then throw "zero denominator"
  if n == 0 then return 0
  let e := (n.log2 : Int) - d.log2
  let e := if n <<< (-e).toNat < d <<< e.toNat then e - 1 else e
  if e > 1023 then throw "unresolved floating arithmetic"
  let shift := min (52 - e) 1074
  let a := n <<< shift.toNat
  let b := d <<< (-shift).toNat
  let q := a / b
  let r := 2 * (a % b)
  let q := if r > b || (r == b && q%2 == 1) then q+1 else q
  let result := q.toUInt64.toFloat.scaleB (-shift)
  if !result.isFinite then throw "unresolved floating arithmetic"
  return result

def report (s : Maxima) (n kn kd : Nat) : Except String JumpReport := do
  if n == 0 || kn == 0 || kd == 0 then throw "pair or k"
  let k := mkRat kn kd
  let (lo, hi) := piInterval
  let tag ← classify s.direct s.diff (2 * lo / n) (2 * hi / n) k
  let kf ← diagnostic kn kd
  if kf == 0 then throw "pair or k"
  let h := Float.ofBits 0x401921fb54442d18 / n.toUInt64.toFloat
  let sq := #[s.gravityX, s.gravityP, s.centered, s.rough, s.matter, s.scalar, s.curl]
  let mut slots := Array.emptyWithCapacity 7
  let mut top := 0.0
  let mut peak := 0
  for i in [0:7] do
    let half := i == 2 || i == 3
    let v ← diagnostic sq[i]! (if half then 2^514 else 2^512)
    let w := v.sqrt / (if half || i == 5 || i == 6 then h else 1)
    slots := slots.push w
    if w > top then
      top := w
      peak := i
  let ratio := top / (h.sqrt + kf).sqrt
  if !ratio.isFinite then throw "unresolved floating arithmetic"
  return ⟨tag, top, ratio, labels[peak]!, slots⟩

end Guard

def jump (x y : FloatArray) (kn kd : Nat) : Except String JumpReport := do
  if kn == 0 || kd == 0 then throw "pair or k"
  let s ← Guard.maxima x y
  Guard.report s (x.size / 22) kn kd

/-- Domain diagnostics in the priority order of online.py, across all sites.
Nonfinite inputs or intermediate overflow are arithmetic failures. -/
def domain (x : FloatArray) : Option String := Id.run do
  if !Guard.validSize x.size then return some "shape"
  for i in [0:x.size] do
    if !x[i]!.isFinite then return some "nonfinite"
  let mut metric := false
  let mut lapse := false
  let mut timelike := false
  for i in [0:x.size:22] do
    let a := x[i]!
    let b := x[i+1]!
    let c := x[i+2]!
    let d := x[i+3]!
    let n := x[i+4]!
    let u := x[i+5]!
    let v := x[i+6]!
    let minor := a*b - d*d
    let margin := n*n - (a*u*u + 2*d*u*v + b*v*v)
    if !minor.isFinite || !margin.isFinite then return some "domain overflow"
    metric := metric || a ≤ 0 || minor ≤ 0 || c ≤ 0
    lapse := lapse || n ≤ 0
    timelike := timelike || margin ≤ 0
  if metric then return some "metric"
  if lapse then return some "lapse"
  if timelike then return some "timelike"
  return none

end EMKG
