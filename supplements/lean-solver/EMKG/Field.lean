import Std

/-! Three-site Hamiltonian and canonical vector field, with an optional block Jacobian.
The expression graph is built once per call, independently of the site values. Only
structurally zero entries are dropped. No difference quotients enter the derivatives.
-/
namespace EMKG
namespace Site

inductive Op where
  | plus | minus | times | scale | inv | root | sin | cos
  deriving BEq, Inhabited

/-- Provenance of a scale operand. Only the binary64 solver reads the
precomputed floating value of a mesh-dependent or repair coefficient. -/
inductive Factor where
  | fixed | centered | phase (right : Bool) | inverseStep (right : Bool) | flux | repair
  deriving Inhabited

/-- Scalar instruction and its two earlier operands. Zero denotes the constant zero. -/
structure Node where
  op : Op
  i : Nat
  j : Nat
  k : Float
  factor : Factor := .fixed
  deriving Inhabited

private inductive Expr where
  | ref (id : Nat)
  | bin (op : Op) (a b : Expr)
  | square (a : Expr)
  | unary (op : Op) (a : Expr) (k : Float := 0) (factor : Factor := .fixed)
  deriving Inhabited

private instance : Add Expr := ⟨Expr.bin .plus⟩
private instance : Sub Expr := ⟨Expr.bin .minus⟩
private instance : Mul Expr := ⟨Expr.bin .times⟩
private def sc (k : Float) (a : Expr) (factor : Factor := .fixed) := Expr.unary .scale a k factor
private def sq (a : Expr) := Expr.square a
private def inv (a : Expr) := Expr.unary .inv a
private def zero := Expr.ref 0
private abbrev Build := StateM (Array Node)

private def issue (op : Op) (i j : Nat) (k : Float) (factor : Factor := .fixed) : Build Nat := do
  let id := (← get).size
  modify (·.push ⟨op,i,j,k,factor⟩)
  return id

private def lower : Expr → Build Nat
  | .ref id => pure id
  | .bin op a b => do
    let i ← lower a
    let j ← lower b
    if op == .times then
      if i == 0 || j == 0 then return 0
    else
      if j == 0 then return i
      if i == 0 && op == .plus then return j
    issue op i j 0
  | .square a => do
    -- jets.hpp sq takes an already evaluated argument (including trace U).
    let i ← lower a
    if i == 0 then return 0
    issue .times i i 0
  | .unary op a k factor => do
    let i ← lower a
    if op == .scale && (i == 0 || k == 0) then return 0
    issue op i 0 k factor

private def save (a : Expr) : Build Expr := do return .ref (← lower a)

-- Matrix and pair operations from lattice.hpp:8–36.
private abbrev Mat := Nat → Nat → Expr
private def sym (a : Nat → Expr) : Mat := fun i j =>
  if i == j then a i else if i+j == 1 then a 3 else zero

private def product (a b : Mat) : Build Mat := do
  let mut entries := #[]
  for i in [:3] do
    for j in [:3] do
      let mut s := zero
      for k in [:3] do s := s + a i k * b k j
      entries := entries.push (← save s)
  return fun i j => entries[3*i+j]!

private def trace (a : Mat) := a 0 0 + a 1 1 + a 2 2
private def trSquare (a : Mat) :=
  sq (a 0 0) + sq (a 1 1) + sq (a 2 2) + sc 2 (a 0 1) * a 1 0
private def bilinear (m : Mat) (a b : Expr) :=
  m 0 0 * sq a + sc 2 (m 0 1) * a * b + m 1 1 * sq b
private abbrev Pair := Expr × Expr
private def inner (a b : Pair) := a.1 * b.1 + a.2 * b.2
private def transported (angle : Expr) (f g : Pair) (step : Float) (right : Bool) : Build Pair := do
  let t ← save angle
  let s ← save (.unary .sin t)
  let c ← save (.unary .cos t)
  let re ← save (sc (1 / step) (c*g.1 - s*g.2 - f.1) (.inverseStep right))
  let im ← save (sc (1 / step) (s*g.1 + c*g.2 - f.2) (.inverseStep right))
  return (re, im)

-- Exactly 22 centre, 12 left, 10 right leaves, in jets.hpp order.
private def keys : Array (Nat × Nat) := Id.run do
  let mut a := #[]
  for j in [:22] do a := a.push (1,j)
  for j in [0,1,2,3,4,5,6,7,8,9,10,18] do a := a.push (0,j)
  for j in [0,1,2,3,4,5,6,8,9,10] do a := a.push (2,j)
  return a

private def leaves : Array Expr := Id.run do
  let mut a := Array.replicate 66 zero
  for k in [:keys.size] do
    let (b,c) := keys[k]!
    a := a.set! (b*22+c) (.ref (k+1))
  return a

-- Christoffel symbols, their trace and metric contraction, lattice.hpp:57–70.
private def connection (Q qx : Mat) : Build (Array Expr × Array Expr × Array Expr) := do
  let mut gamma := #[]
  let mut tr := Array.replicate 3 zero
  let mut con := Array.replicate 3 zero
  for k in [:3] do
    for i in [:3] do
      for j in [:3] do
        let mut t := zero
        for m in [:3] do
          let mut a := zero
          if i == 0 then a := a + qx m j
          if j == 0 then a := a + qx m i
          if m == 0 then a := a - qx i j
          t := t + Q k m * a
        let g ← save (sc 0.5 t)
        gamma := gamma.push g
        if k == j then tr := tr.set! i (← save (tr[i]! + g))
        con := con.set! k (← save (con[k]! + Q i j * g))
  return (gamma,tr,con)

private def hamiltonian (h repair : Float) : Build Nat := do
  let l := fun j : Nat => leaves[j]!
  let u := fun j : Nat => leaves[22+j]!
  let r := fun j : Nat => leaves[44+j]!
  let mut ys := #[]
  let mut zs := #[]
  for a in [:7] do
    ys := ys.push (← save (sc (0.5/h) (r a - l a) .centered))
    zs := zs.push (← save (sc (0.5/h) ((r a - u a) + (l a - u a)) .centered))
  let y := fun j : Nat => ys[j]!
  let z := fun j : Nat => zs[j]!
  let q := sym u
  let P := sym (fun j => u (11+j))
  let qx := sym y
  let qz := sym z
  let det2 ← save (u 0 * u 1 - sq (u 3))
  let inv2 ← save (inv det2)
  let v ← save (.unary .root (det2 * u 2))
  let iv ← save (inv v)
  let q00 ← save (u 1 * inv2)
  let q11 ← save (u 0 * inv2)
  let q01 ← save (sc (-1) (u 3) * inv2)
  let q22 ← save (inv (u 2))
  let Q := sym (fun j => #[q00,q11,q22,q01][j]!)
  let N := u 4
  let bx := u 5
  let by' := u 6
  let s := u 15
  let rx := u 16
  let ry := u 17
  let qp ← product q P
  let U ← product Q qz
  let B ← product Q qx
  let BQ ← product B Q
  let tau ← save (trace qp)
  let kin ← save (N*iv*(trSquare qp - sc 0.5 (sq tau)))
  let (gamma,tr,con) ← connection Q qx
  let G := fun k i j : Nat => gamma[9*k+3*i+j]!
  let mut curv := zero
  let mut lie := zero
  let coeff ← save (y 4 + sc 0.5 N * trace B)
  for i in [:3] do
    for j in [:3] do
      let dS ← save (v * (coeff * Q i j - N * BQ i j))
      curv ← save (curv + dS * (G 0 i j - (if j == 0 then tr[i]! else zero)))
      let mut quad := zero
      for k in [:3] do
        for m in [:3] do
          quad := quad + (G k k m * G m i j - G k j m * G m i k)
      let quad' ← save quad
      curv ← save (curv - N * v * Q i j * quad')
      lie ← save (lie + P i j * bx * qx i j)
      if i == 0 then
        lie ← save (lie + sc 2 (P i j) * (q 0 j * y 5 + q 1 j * y 6))
  let driver ← save (
    s * (bx*y 4 - sc 0.5 (sq N)*iv*tau + sc 0.125 (sq N)*N*iv*s)
    + rx * (bx*y 5 + sq N*con[0]! - N*Q 0 0*y 4)
    + ry * (bx*y 6 + sq N*con[1]! - N*Q 1 0*y 4)
    - sc 0.5 (sq N)*N*iv*bilinear Q rx ry)
  let R ← save (sc 0.5 v * Q 0 0 * (
    N * (sc 0.5 (trSquare U) - sc 0.25 (sq (trace U))) - trace U * z 4
    + (sq (z 4) - bilinear q (z 5) (z 6)) * inv N))
  let mut H ← save (kin + curv + lie + driver + sc repair R .repair)
  -- Both orientations use the outgoing x-edge of its owning site.
  let phi := (u 9, u 10)
  let p := (u 20, u 21)
  for right in [false,true] do
    let step := if right then h else -h
    let near := if right then r else l
    let edge := if right then u else l
    let Ex := edge 18
    let Ey := u 19
    let Wx ← transported (sc (2*step) (edge 7) (.phase right)) phi (near 9, near 10) step right
    let Wy ← transported (sc (2*step) (u 8) (.phase right)) phi phi step right
    let F ← save (sc (0.5/(h*h)) (.unary .sin (sc (2*step) (near 8 - u 8) (.phase right))) .flux)
    let scalar ← save (
      Q 0 0 * inner Wx Wx + sc 2 (Q 0 1) * inner Wx Wy + Q 1 1 * inner Wy Wy)
    let matter ← save (
      sc 0.5 N * (iv * (bilinear q Ex Ey + inner p p)
        + v * (inv2*sq F + scalar + inner phi phi))
      + bx * (Ey*F + inner p Wx) + by' * (inner p Wy - Ex*F))
    H ← save (H + sc 0.5 matter)
  lower H

/-- All 44 leaf addresses, output index, and the same expression topology
as the floating field. Positive dummy scale values keep every repair term.
Exact consumers reconstruct nonconstant coefficients from the Factor tags. -/
def graph : Array (Nat × Nat) × Nat × Array Node :=
  (keys, (hamiltonian 1 1).run (Array.replicate 45 default))

-- Tape layout per node: value, a, b, aa, adjoint, then (if requested)
-- 44 tangents and 44 adjoint tangents. ab=1 only for a product, bb=0.
private structure Instruction where
  op : Op
  p : USize
  i : USize
  j : USize
  k : Float
  forward : ByteArray
  backward : ByteArray
  deriving Inhabited

private def columns (mask : UInt64) : ByteArray := Id.run do
  let mut a := ByteArray.empty
  if mask != 0 then
    for c in [:44] do
      if mask &&& ((1 : UInt64) <<< c.toUInt64) != 0 then a := a.push c.toUInt8
  return a

/-- Precompute structural tangent and dual supports. For z = a*b the dual
of a can depend on the tangent of b, and conversely. For a nonlinear unary
operator it can depend on its own operand's tangent. -/
private def compile (nodes : Array Node) (jac : Bool) (stride : Nat) :
    Array Instruction × Array ByteArray := Id.run do
  let mut dep := Array.replicate nodes.size (0 : UInt64)
  if jac then
    for c in [:44] do dep := dep.set! (c+1) (1 <<< c.toUInt64)
    for p in [45:nodes.size] do
      let n := nodes[p]!
      dep := dep.set! p (dep[n.i]! ||| dep[n.j]!)
  let mut dual := Array.replicate nodes.size (0 : UInt64)
  let mut program := #[]
  for t in [:nodes.size-45] do
    let p := nodes.size-1-t
    let n := nodes[p]!
    let mut left := dual[p]!
    let mut right := dual[p]!
    if jac then
      match n.op with
      | .times =>
        left := left ||| dep[n.j]!
        right := right ||| dep[n.i]!
      | .plus | .minus | .scale => pure ()
      | _ => left := left ||| dep[n.i]!
      dual := dual.set! n.i (dual[n.i]! ||| left)
      if n.j != 0 then dual := dual.set! n.j (dual[n.j]! ||| right)
    program := program.push (⟨n.op, (p*stride).toUSize, (n.i*stride).toUSize,
      (n.j*stride).toUSize, n.k, columns dep[p]!, columns (left ||| right)⟩ : Instruction)
  return (program.reverse, (dual.extract 1 45).map columns)

@[inline] private def readAt (a : @& FloatArray) (i : USize) := a.get! i.toNat
@[inline] private def writeAt (a : FloatArray) (i : USize) (v : Float) := a.set! i.toNat v
@[inline] private def addAt (a : FloatArray) (i : USize) (v : Float) :=
  writeAt a i (readAt a i + v)

private def evaluate (code : @& Array Instruction) (jac : Bool) (target : USize)
    (work : FloatArray) : FloatArray := Id.run do
  let mut w := work
  for s in code do
    let x := readAt w s.i
    let y := readAt w s.j
    let (v,a,b,aa) : Float × Float × Float × Float :=
      match s.op with
      | .plus => (x+y, 1, 1, 0)
      | .minus => (x-y, 1, -1, 0)
      | .times => (x*y, y, x, 0)
      | .scale => (s.k*x, s.k, 0, 0)
      | .inv =>
        let q := 1 / x
        (q, -q*q, 0, 2*q*q*q)
      | .root =>
        let q := Float.sqrt x
        (q, 0.5/q, 0, -0.25/(q*q*q))
      | .sin => (Float.sin x, Float.cos x, 0, -Float.sin x)
      | .cos => (Float.cos x, -Float.sin x, 0, -Float.cos x)
    w := writeAt w s.p v
    w := writeAt w (s.p+1) a
    w := writeAt w (s.p+2) b
    w := writeAt w (s.p+3) aa
    if jac then
      for col in s.forward do
        let d := 5 + col.toUSize
        w := writeAt w (s.p+d) (a * readAt w (s.i+d) + b * readAt w (s.j+d))
  w := writeAt w (target+4) 1
  for t in [:code.size] do
    let s := code[code.size-1-t]!
    let bar := readAt w (s.p+4)
    let a := readAt w (s.p+1)
    let b := readAt w (s.p+2)
    w := addAt w (s.i+4) (a*bar)
    if s.j != 0 then w := addAt w (s.j+4) (b*bar)
    if jac then
      let aa := readAt w (s.p+3)
      let ab : Float := if s.op == .times then 1 else 0
      for col in s.backward do
        let d := 5 + col.toUSize
        let di := readAt w (s.i+d)
        let dj := readAt w (s.j+d)
        let du := readAt w (s.p+d+44)
        w := addAt w (s.i+d+44) (a*du + bar*(aa*di + ab*dj))
        if s.j != 0 then w := addAt w (s.j+d+44) (b*du + bar*ab*di)
  return w

private def zeros (n : Nat) : FloatArray := Id.run do
  let mut a := FloatArray.emptyWithCapacity n
  for _ in [:n] do a := a.push 0
  return a

private def compute (x : @& FloatArray) (needJac : Bool) (repair : Float) :
    Float × FloatArray × FloatArray := Id.run do
  let L := x.size / 22
  if L < 8 || 22*L != x.size then return panic! "EMKG.field: invalid lattice size"
  let h := 2 * Float.acos (-1) / L.toFloat
  let (out, nodes) := (hamiltonian h repair).run (Array.replicate 45 default)
  let stride := if needJac then 93 else 5
  let (code, support) := compile nodes needJac stride
  let target := (out*stride).toUSize
  let mut initial := zeros (nodes.size*stride)
  if needJac then
    for j in [:44] do initial := initial.set! ((j+1)*stride+5+j) 1
  let mut H : Float := 0
  let mut f := zeros x.size
  let mut J := if needJac then zeros (L*5*22*22) else FloatArray.empty
  for i in [:L] do
    let nb := #[(i+L-1)%L,i,(i+1)%L]
    let mut w := initial
    for j in [:44] do
      let (side,col) := keys[j]!
      w := w.set! ((j+1)*stride) (x.get! (nb[side]!*22+col))
    let site := evaluate code needJac target w
    H := H + readAt site target
    for j in [:44] do
      let (side,col) := keys[j]!
      let pos := nb[side]!
      let row := (col+11)%22
      let mult : Float := (if col < 11 then -1 else 1) * (if col%11 == 3 then 0.5 else 1)
      let base := ((j+1)*stride).toUSize
      f := addAt f (pos*22+row).toUSize (mult*readAt site (base+4))
      if needJac then
        let block := ((pos*5+2-side)*22+row)*22
        for c in support[j]! do
          let (b,k) := keys[c.toNat]!
          let idx := block + b*484 + k
          J := addAt J idx.toUSize (mult * readAt site (base+49+c.toUSize))
  return (H,f,J)

end Site

/-- Unweighted Hamiltonian, canonical vector field, and (when requested)
its raw derivative. J[i][d+2][r][c] = ∂f[i,r]/∂x[(i+d) mod L,c], row-major.
Requires a valid physical state with L ≥ 8, 22 components per site. -/
def field (x : FloatArray) (needJac : Bool) (repair : Float := 1.0) :
    Float × FloatArray × FloatArray := Site.compute x needJac repair

end EMKG
