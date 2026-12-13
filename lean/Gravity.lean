import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Gravitational principal algebra for the repaired EMKG Hamiltonian

The formulas are those of §3 of Jacek Feliks's 11 December 2026 draft,
in the normalized orthonormal frame. The direction is an arbitrary real
three-vector. No rotation to an axis is assumed. The curvature form is
computed from the two Christoffel contractions of Appendix A.

This file does not establish the analytic estimates or the change of
frame at a general background metric.
-/

noncomputable section

namespace Repair.Gravity

/-- Symmetric tensor, lapse and shift, with independent real components. -/
@[ext] structure Jet where
  xx : ℝ
  yy : ℝ
  zz : ℝ
  xy : ℝ
  xz : ℝ
  yz : ℝ
  n : ℝ
  u : ℝ
  v : ℝ
  w : ℝ

structure Dir where
  x : ℝ
  y : ℝ
  z : ℝ

def tr (X : Jet) := X.xx + X.yy + X.zz

/-- The factor 2 implements the Frobenius pairing on symmetric tensors. -/
def pair (X Y : Jet) :=
  X.xx * Y.xx + X.yy * Y.yy + X.zz * Y.zz +
  2 * (X.xy * Y.xy + X.xz * Y.xz + X.yz * Y.yz) +
  X.n * Y.n + X.u * Y.u + X.v * Y.v + X.w * Y.w

def K (P : Jet) : Jet :=
  ⟨2 * P.xx - (tr P + P.n / 2), 2 * P.yy - (tr P + P.n / 2),
   2 * P.zz - (tr P + P.n / 2), 2 * P.xy, 2 * P.xz, 2 * P.yz,
   -tr P / 2 + P.n / 4, -P.u, -P.v, -P.w⟩

def T (X : Jet) : Jet :=
  ⟨X.xx / 2 - (tr X + 2 * X.n) / 4, X.yy / 2 - (tr X + 2 * X.n) / 4,
   X.zz / 2 - (tr X + 2 * X.n) / 4, X.xy / 2, X.xz / 2, X.yz / 2,
   X.n - tr X / 2, -X.u, -X.v, -X.w⟩

theorem kinetic_inverse (X : Jet) : K (T X) = X := by
  apply Jet.ext <;> simp [K, T, tr] <;> ring

theorem inverse_kinetic (P : Jet) : T (K P) = P := by
  apply Jet.ext <;> simp [K, T, tr] <;> ring

def tensorSq (X : Jet) :=
  X.xx ^ 2 + X.yy ^ 2 + X.zz ^ 2 + 2 * (X.xy ^ 2 + X.xz ^ 2 + X.yz ^ 2)

def kineticDensity (P : Jet) :=
  tensorSq P - (tr P) ^ 2 / 2 - P.n * tr P / 2 + P.n ^ 2 / 8 -
  (P.u ^ 2 + P.v ^ 2 + P.w ^ 2) / 2

theorem kinetic_density (P : Jet) : pair P (K P) / 2 = kineticDensity P := by
  simp only [kineticDensity, tensorSq, pair, K, tr]
  ring

theorem repair_form (X : Jet) :
    pair X (T X) = tensorSq X / 2 - (tr X) ^ 2 / 4 - X.n * tr X +
      X.n ^ 2 - (X.u ^ 2 + X.v ^ 2 + X.w ^ 2) := by
  simp only [tensorSq, pair, T, tr]
  ring

def dot (l r : Dir) := l.x * r.x + l.y * r.y + l.z * r.z

def mul (X : Jet) (l : Dir) : Dir :=
  ⟨X.xx * l.x + X.xy * l.y + X.xz * l.z,
   X.xy * l.x + X.yy * l.y + X.yz * l.z,
   X.xz * l.x + X.yz * l.y + X.zz * l.z⟩

def A (l : Dir) (X : Jet) : Jet :=
  ⟨2 * l.x * X.u, 2 * l.y * X.v, 2 * l.z * X.w,
   l.x * X.v + l.y * X.u, l.x * X.w + l.z * X.u, l.y * X.w + l.z * X.v,
   0, (mul X l).x - (tr X / 2 + X.n) * l.x,
   (mul X l).y - (tr X / 2 + X.n) * l.y,
   (mul X l).z - (tr X / 2 + X.n) * l.z⟩

/-- The full bilinear skew identity, with independent arguments. -/
theorem skew (l : Dir) (X Y : Jet) :
    pair X (T (A l Y)) = -pair Y (T (A l X)) := by
  simp only [pair, T, A, mul, tr]
  ring

inductive Axis where
  | x | y | z

def sum3 (f : Axis → ℝ) := f .x + f .y + f .z

def entry (X : Jet) : Axis → Axis → ℝ
  | .x, .x => X.xx
  | .y, .y => X.yy
  | .z, .z => X.zz
  | .x, .y | .y, .x => X.xy
  | .x, .z | .z, .x => X.xz
  | .y, .z | .z, .y => X.yz

def component (l : Dir) : Axis → ℝ
  | .x => l.x
  | .y => l.y
  | .z => l.z

def delta : Axis → Axis → ℝ
  | .x, .x | .y, .y | .z, .z => 1
  | _, _ => 0

def gamma (l : Dir) (X : Jet) (k i j : Axis) :=
  (component l i * entry X j k + component l j * entry X i k -
    component l k * entry X i j) / 2

/-- First variation of the lapse times the densitized inverse metric. -/
def dS (X : Jet) (i j : Axis) :=
  (X.n + tr X / 2) * delta i j - entry X i j

def gammaDerivative (l : Dir) (X : Jet) :=
  sum3 fun i => sum3 fun j => sum3 fun k =>
    (gamma l X k i j * component l k - gamma l X k i k * component l j) * dS X i j

/-- The background inverse metric is the identity, so the trace sets j = i. -/
def gammaProduct (l : Dir) (X : Jet) :=
  sum3 fun i => sum3 fun k => sum3 fun a =>
    gamma l X k k a * gamma l X a i i - gamma l X k i a * gamma l X a i k

def B (l : Dir) (X : Jet) := 2 * (gammaDerivative l X - gammaProduct l X)

def B₀ (l : Dir) (X : Jet) :=
  dot l l * (tensorSq X - (tr X) ^ 2) / 2 - dot (mul X l) (mul X l) +
    tr X * dot l (mul X l)

set_option maxHeartbeats 8000000 in
theorem gamma_derivative (l : Dir) (X : Jet) :
    gammaDerivative l X = B₀ l X + X.n * (dot l (mul X l) - dot l l * tr X) := by
  simp [gammaDerivative, sum3, gamma, component, dS, entry, delta, B₀, dot, mul, tensorSq, tr]
  ring

set_option maxHeartbeats 8000000 in
theorem gamma_product (l : Dir) (X : Jet) :
    gammaProduct l X = B₀ l X / 2 := by
  simp [gammaProduct, sum3, gamma, component, entry, B₀, dot, mul, tensorSq, tr]
  ring

set_option maxHeartbeats 4000000 in
/-- The polynomial matching identity for all ten components and every direction. -/
theorem matching (l : Dir) (X : Jet) :
    B l X - pair (A l X) (T (A l X)) = dot l l * pair X (T X) := by
  rw [B, gamma_derivative, gamma_product]
  simp only [pair, A, T, B₀, tensorSq, mul, dot, tr]
  ring

/-! ## Operators in the principal part of the compatible evolution

The following formulas give the adjoint of the gauge map and the action
of the curvature Hessian. Their definitions are validated by the pairing
and polarization identities below.
-/

def add (X Y : Jet) : Jet :=
  ⟨X.xx + Y.xx, X.yy + Y.yy, X.zz + Y.zz, X.xy + Y.xy, X.xz + Y.xz,
   X.yz + Y.yz, X.n + Y.n, X.u + Y.u, X.v + Y.v, X.w + Y.w⟩

def scale (s : ℝ) (X : Jet) : Jet :=
  ⟨s * X.xx, s * X.yy, s * X.zz, s * X.xy, s * X.xz,
   s * X.yz, s * X.n, s * X.u, s * X.v, s * X.w⟩

def adjointA (l : Dir) (P : Jet) : Jet :=
  let t := l.x * P.u + l.y * P.v + l.z * P.w
  ⟨l.x * P.u - t / 2, l.y * P.v - t / 2, l.z * P.w - t / 2,
   (l.x * P.v + l.y * P.u) / 2, (l.x * P.w + l.z * P.u) / 2,
   (l.y * P.w + l.z * P.v) / 2, -t, 2 * (mul P l).x, 2 * (mul P l).y,
   2 * (mul P l).z⟩

theorem adjoint_gauge (l : Dir) (P X : Jet) :
    pair P (A l X) = pair X (adjointA l P) := by
  simp only [pair, A, adjointA, tr, mul]
  ring

def curvatureAction (l : Dir) (X : Jet) : Jet :=
  let s := dot l l
  let u := mul X l
  let a := dot l u
  let r := tr X / 2 + X.n
  let c := a / 2 - s * r
  ⟨s * X.xx / 2 + c - l.x * u.x + r * l.x ^ 2,
   s * X.yy / 2 + c - l.y * u.y + r * l.y ^ 2,
   s * X.zz / 2 + c - l.z * u.z + r * l.z ^ 2,
   s * X.xy / 2 - (l.x * u.y + l.y * u.x) / 2 + r * l.x * l.y,
   s * X.xz / 2 - (l.x * u.z + l.z * u.x) / 2 + r * l.x * l.z,
   s * X.yz / 2 - (l.y * u.z + l.z * u.y) / 2 + r * l.y * l.z,
   a - s * tr X, 0, 0, 0⟩

set_option maxHeartbeats 4000000 in
/-- Identify the operator directly with the polarized Christoffel expression. -/
theorem curvature_polarization (l : Dir) (X Y : Jet) :
    pair Y (curvatureAction l X) = (B l (add X Y) - B l X - B l Y) / 2 := by
  simp only [B, gamma_derivative, gamma_product, pair, curvatureAction, B₀,
    dot, mul, tensorSq, tr, add]
  ring

set_option maxHeartbeats 4000000 in
theorem matching_bilinear (l : Dir) (X Y : Jet) :
    pair Y (curvatureAction l X) - pair (A l Y) (T (A l X)) =
      dot l l * pair Y (T X) := by
  simp only [pair, curvatureAction, A, T, dot, mul, tr]
  ring

/-- The coefficient of the differentiated momentum vanishes. -/
theorem cancel_momentum (l : Dir) (P : Jet) :
    K (adjointA l P) = scale (-1) (A l (K P)) := by
  apply Jet.ext <;> simp only [K, adjointA, A, tr, mul, scale] <;> ring

set_option maxHeartbeats 4000000 in
/-- The rank-one spatial symbol of the compatible wave system. -/
theorem wave_coefficient (l : Dir) (X : Jet) :
    add (K (curvatureAction l X)) (A l (A l X)) = scale (dot l l) X := by
  apply Jet.ext <;> simp only [add, K, curvatureAction, A, tr, mul, dot, scale] <;> ring

/-- The coefficient of the complementary restoring force is uniquely
determined once the wave coefficient has been fixed. -/
theorem restoring_iff (X V : Jet) (s : ℝ) :
    K V = scale s X ↔ V = T (scale s X) := by
  constructor
  · intro h
    rw [← h, inverse_kinetic]
  · intro h
    rw [h, kinetic_inverse]

theorem kinetic_polarization (P Q : Jet) :
    pair P (K Q) = kineticDensity (add P Q) - kineticDensity P - kineticDensity Q := by
  simp only [pair, K, kineticDensity, add, tensorSq, tr]
  ring

def sumDir (l r : Dir) : Dir := ⟨l.x + r.x, l.y + r.y, l.z + r.z⟩

/-- Polarize the two spatial slots of the Hessian. -/
def mixedCurvature (l r : Dir) (X : Jet) :=
  scale (1 / 2) (add (curvatureAction (sumDir l r) X)
    (scale (-1) (add (curvatureAction l X) (curvatureAction r X))))

set_option maxHeartbeats 10000000 in
/-- Coefficient for compatible mixed second derivatives. Commuting differences
retain the symmetric part of the two residual gauge factors. -/
theorem mixed_wave_coefficient (l r : Dir) (X : Jet) :
    add (K (mixedCurvature l r X))
      (scale (1 / 2) (add (A l (A r X)) (A r (A l X)))) =
    scale (dot l r) X := by
  apply Jet.ext <;>
    simp only [mixedCurvature, sumDir, add, K, curvatureAction, A, tr, mul, dot, scale] <;>
    ring

/-- The tensor here already represents q^(-1/2) (R q) q^(-1/2), and
the last three entries represent q^(1/2) (R β). Normalize the latter
and the lapse difference by the background lapse. -/
def normalizedDifference (V : Jet) (N : ℝ) : Jet :=
  { V with n := V.n / N, u := V.u / N, v := V.v / N, w := V.w / N }

/-- With the frame specified above, the kinetic correction splits into the
physical lapse correction and the purely gauge potential of §2. -/
theorem split_repair (V : Jet) (N v κ qii : ℝ) (hN : N ≠ 0) (hκ : κ ≠ 0) :
    N ^ 2 * qii * v / (2 * κ * N) *
      pair (normalizedDifference V N) (T (normalizedDifference V N)) =
    v * qii / (2 * κ) *
      (N * (tensorSq V / 2 - (tr V) ^ 2 / 4) - tr V * V.n) +
    v * qii / (2 * κ * N) * (V.n ^ 2 - (V.u ^ 2 + V.v ^ 2 + V.w ^ 2)) := by
  rw [repair_form]
  simp only [normalizedDifference, tr, tensorSq]
  field_simp
  ring

#print axioms kinetic_inverse
#print axioms inverse_kinetic
#print axioms kinetic_density
#print axioms repair_form
#print axioms skew
#print axioms gamma_derivative
#print axioms gamma_product
#print axioms matching

#print axioms adjoint_gauge
#print axioms curvature_polarization
#print axioms matching_bilinear
#print axioms cancel_momentum
#print axioms wave_coefficient
#print axioms restoring_iff

#print axioms kinetic_polarization
#print axioms mixed_wave_coefficient
#print axioms split_repair

end Repair.Gravity
