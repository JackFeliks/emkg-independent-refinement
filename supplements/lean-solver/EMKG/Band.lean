import Std

/-! Periodic five-site, 22-component midpoint solve. All storage and arithmetic
are Lean code. Scalar partial pivoting is restricted to the live lower band. -/

namespace EMKG

/-- Reusable factorization of a single midpoint matrix. -/
structure BandLU where
  private mk ::
  private sites : Nat
  private ab : FloatArray
  private piv : Array Nat
  private upper : Array Nat
  private lower : Array Nat

namespace Band

-- In folded order 0, L-1, 1, L-2, ... a displacement of two sites moves
-- at most four blocks. The two opposite scalar corners add another 21.
private abbrev bw := 109
private abbrev stride := 328  -- 109 below + diagonal + 218 above, including fill
private def fold (L i : Nat) := min (2*i) (2*(L-i)-1)

-- Checked machine-word indices avoid boxing the column index on every
-- scalar update. The native CLI sets exit-on-panic before using these helpers.
-- Library callers must provide their own panic policy.
private theorem bound {a : FloatArray} {i : USize} (h : i < a.usize) : i.toNat < a.size :=
  Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) (Nat.mod_le a.size USize.size)

@[inline] private def readAt (a : FloatArray) (i : USize) : Float :=
  if h : i < a.usize then a.uget i (bound h) else panic! "band read index"

@[inline] private def writeAt (a : FloatArray) (i : USize) (v : Float) : FloatArray :=
  if h : i < a.usize then a.uset i v (bound h) else panic! "band write index"

@[noinline] private def zero : Float := 0.0
@[noinline] private def one : Float := 1.0

private def zeros (n : Nat) : FloatArray := Id.run do
  let mut a := FloatArray.emptyWithCapacity n
  for _ in *...n.toUSize do a := a.push zero
  return a

-- Row i, column j lives at i*stride + bw + j - i. A column step down one
-- row therefore costs stride-1. Keep the whole live pivot row contiguous.
private def pack (L : Nat) (jac : FloatArray) (k : Float) : Except String FloatArray := do
  let mut a := zeros (L * 22 * stride)
  let scale := -0.5 * k
  for i in [:L] do
    let row := 22 * fold L i
    for d in [:5] do
      let col := 22 * fold L ((i + L + d - 2) % L)
      for r in [:22] do
        let src := (((i*5 + d)*22 + r)*22).toUSize
        let dst := ((row+r)*(stride-1) + bw + col).toUSize
        for c in *...(22 : USize) do
          let v := readAt jac (src+c) * scale
          if !v.isFinite then throw "non-finite midpoint matrix entry"
          if v != zero then a := writeAt a (dst+c) v
      if d == 2 then
        for r in [:22] do
          let pos := (row+r)*stride + bw
          a := a.set! pos (a.get! pos + one)
  return a

private def swapRows (a : FloatArray) (x y count : USize) : FloatArray := Id.run do
  let mut a := a
  for t in *...count do
    let i := x+t
    let j := y+t
    let v := readAt a i
    a := writeAt a i (readAt a j)
    a := writeAt a j v
  return a

-- Apply one row update after its multiplier has been recorded.
private def eliminate (a : FloatArray) (src dst width : USize) (m : Float) : FloatArray := Id.run do
  let mut a := a
  for t in (1 : USize)...(width+1) do
    let u := readAt a (src+t)
    if u != zero then
      let j := dst+t
      a := writeAt a j (readAt a j - m*u)
  return a

/-- Input is the raw field Jacobian J[i][offset+2][r][c] in row-major
order. Row r at site i couples to c at (i+offset) modulo L. -/
def factor (L : Nat) (jac : FloatArray) (k : Float) : Except String BandLU := do
  let n := 22 * L
  if L < 8 || n > 2147483647 || n * stride >= USize.size then
    throw "invalid band lattice size"
  if jac.size != n * 5 * 22 then throw "invalid Jacobian size"
  if !k.isFinite then throw "non-finite midpoint step"
  let mut a ← pack L jac k
  let mut piv := Array.emptyWithCapacity n
  let mut upper := Array.emptyWithCapacity n
  let mut lower := Array.emptyWithCapacity n
  let mut right := 0
  for j in [:n] do
    let diag := (j*stride + bw).toUSize
    let below := (min bw (n-1-j)).toUSize
    let mut best := zero
    let mut shift : USize := 0
    for d in *...(below+1) do
      let v := (readAt a (diag + d*327)).abs
      if !v.isFinite then throw s!"non-finite pivot candidate in column {j}"
      if v > best then
        best := v
        shift := d
    if best == zero then throw s!"singular midpoint matrix in column {j}"
    let p := j + shift.toNat
    piv := piv.push p
    -- Previous updates reach at most 'right', while the new pivot may
    -- introduce entries through p+bw. Never swap earlier multipliers.
    right := max right (min (n-1) (p+bw))
    let extent := (right-j).toUSize
    if shift != 0 then a := swapRows a diag (diag+shift*327) (extent+1)
    let mut width : USize := 0
    for d in (1 : USize)...(extent+1) do
      let v := readAt a (diag+d)
      if !v.isFinite then throw s!"non-finite upper entry in row {j}"
      if v != zero then width := d
    upper := upper.push width.toNat
    let pivot := readAt a diag
    -- Row j is now retired. Its slots left of the diagonal are dead:
    -- every earlier multiplier is already in its own retired pivot row.
    -- Store this column of multipliers there in reverse order, keeping
    -- both triangular solves contiguous without a second matrix.
    let mut height : USize := 0
    for d in (1 : USize)...(below+1) do
      let dst := diag + d*327
      let v := readAt a dst
      if v == zero then
        a := writeAt a (diag-d) zero
      else
        height := d
        let m := v / pivot
        a := writeAt a (diag-d) m
        a := eliminate a diag dst width m
    lower := lower.push height.toNat
  return ⟨L, a, piv, upper, lower⟩

private def reorder (L : Nat) (x : FloatArray) (back : Bool) : FloatArray := Id.run do
  let mut y := zeros (22*L)
  for i in [:L] do
    let a := 22*i
    let b := 22*fold L i
    let src := if back then b else a
    let dst := if back then a else b
    for r in [:22] do y := y.set! (dst+r) (x.get! (src+r))
  return y

/-- Reuse the factorization for one right-hand side in physical order. -/
def solve (lu : BandLU) (rhs : FloatArray) : Except String FloatArray := do
  let n := 22 * lu.sites
  if rhs.size != n then throw "invalid band right-hand side size"
  let mut x := reorder lu.sites rhs false
  let a := lu.ab
  -- Apply swaps interleaved with elimination, as stored by factor.
  for j in [:n] do
    let p := lu.piv[j]!
    let v := x.get! p
    if !v.isFinite then throw s!"non-finite forward solve in row {j}"
    if p != j then
      x := x.set! p (x.get! j)
      x := x.set! j v
    if v != zero then
      let diag := (j*stride + bw).toUSize
      let stop := lu.lower[j]!.toUSize+1
      for d in (1 : USize)...stop do
        let m := readAt a (diag-d)
        if m != zero then
          let i := j.toUSize+d
          x := writeAt x i (readAt x i - m*v)
  for t in [:n] do
    let j := n-1-t
    let diag := (j*stride + bw).toUSize
    let mut v := x.get! j
    for d in (1 : USize)...(lu.upper[j]!.toUSize+1) do
      let u := readAt a (diag+d)
      if u != zero then v := v - u*readAt x (j.toUSize+d)
    let y := v / readAt a diag
    if !y.isFinite then throw s!"non-finite back solve in row {j}"
    x := x.set! j y
  return reorder lu.sites x true

end Band

export Band (factor solve)
end EMKG
