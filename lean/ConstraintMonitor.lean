import ConstraintEndpoint

/-! A single nonnegative observable. The norm is a fixed coordinate norm
on four canonical components. No coercivity of the ADM kinetic term is used. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Set Filter Physical Repair.Midpoint Repair.Midpoint.Gauge
open scoped ContDiff Topology Matrix
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

namespace ADM
open ConstraintContact
variable {κ e μ T : ℝ} {f : Fields}

def squares (a : Scalar) (b : Axis → Scalar) : Scalar := fun z =>
  a z * a z + b 0 z * b 0 z + b 1 z * b 1 z + b 2 z * b 2 z

def monitor (f : Fields) : ℝ → ℝ := spatialIntegral (squares (πN f) (πB f))

theorem squares_smooth {a : Scalar} {b : Axis → Scalar} (ha : ContDiff ℝ ∞ a)
    (hb : ∀ i, ContDiff ℝ ∞ (b i)) : ContDiff ℝ ∞ (squares a b) :=
  (((ha.mul ha).add ((hb 0).mul (hb 0))).add ((hb 1).mul (hb 1))).add ((hb 2).mul (hb 2))

theorem squares_nonneg (a : Scalar) (b : Axis → Scalar) (z : SpaceTime) :
    0 ≤ squares a b z := by
  simp only [squares,← sq]
  positivity

theorem squares_zero (a : Scalar) (b : Axis → Scalar) (z : SpaceTime) :
    squares a b z = 0 ↔ a z = 0 ∧ ∀ i, b i z = 0 := by
  simp only [squares,← sq]
  constructor
  · intro h
    have H := sq_nonneg (a z)
    have A := sq_nonneg (b 0 z)
    have B := sq_nonneg (b 1 z)
    have C := sq_nonneg (b 2 z)
    refine ⟨by nlinarith,fun i => ?_⟩
    fin_cases i <;> simp <;> nlinarith
  · rintro ⟨h,g⟩
    simp [h,g]

theorem D_add_scalar {u v : Scalar} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (k : ℕ) :
    D k (fun z => u z + v z) = fun z => D k u z + D k v z := by
  induction k generalizing u v with
  | zero => rfl
  | succ k ih =>
    have h : dt (fun z => u z + v z) = fun z => dt u z + dt v z := by
      funext z
      exact (Gowdy.line_derivative (hu.add hv) z timeAxis).unique
        ((Gowdy.line_derivative hu z timeAxis).fun_add (Gowdy.line_derivative hv z timeAxis))
    rw [D,h,ih (smooth_dt hu) (smooth_dt hv)]
    rfl

theorem periodic_scalar_D {u : Scalar} (hu : ContDiff ℝ ∞ u)
    (p : FieldPeriodic u) (n : ℕ) : FieldPeriodic (D n u) := by
  induction n with
  | zero => exact p
  | succ k ih =>
    rw [D_succ]
    exact field_derivative_periodic (smooth_D hu k) ih timeAxis

theorem integral_slice {u v : Scalar} (eq : ∀ x : Spatial, u (0,x)=v (0,x)) :
    spatialIntegral u 0 = spatialIntegral v 0 := by
  unfold spatialIntegral
  simp only [eq]

theorem integral_zero_slice {u : Scalar} (eq : ∀ x : Spatial, u (0,x)=0) :
    spatialIntegral u 0 = 0 := by
  unfold spatialIntegral
  simp [eq]

def jetPower (f : Fields) (n : ℕ) : Scalar :=
  squares (D n (πN f)) (fun i => D n (πB f i))

theorem jetPower_zero (hf : RegularFields f) (hp : PeriodicFields f) (n : ℕ)
    (h : spatialIntegral (fun z => ((2*n).choose n : ℝ) * jetPower f n z) 0 = 0)
    (x : Spatial) : D n (πN f) (0,x) = 0 ∧ ∀ i, D n (πB f i) (0,x) = 0 := by
  have C : 0 < ((2*n).choose n : ℝ) := by
    exact_mod_cast Nat.choose_pos (show n ≤ 2*n by omega)
  have A := smooth_D (πN_smooth hf) n
  have B (i : Axis) := smooth_D (πB_smooth hf i) n
  have P : FieldPeriodic (D n (πN f)) :=
    periodic_scalar_D (πN_smooth hf) (fun t x y r => congrArg N (hp.P t x y r)) n
  have Q (i : Axis) : FieldPeriodic (D n (πB f i)) :=
    periodic_scalar_D (πB_smooth hf i) (fun t x y r =>
      congrArg (fun p => shift p i) (hp.P t x y r)) n
  have U : FieldPeriodic (fun z => ((2*n).choose n : ℝ) * jetPower f n z) := by
    intro t a b r
    simp only [jetPower,squares,P t a b r,fun i => Q i t a b r]
  have F : Continuous (jetPower f n) := (squares_smooth A B).continuous
  have W := periodic_integral_zero (continuous_const.mul F) U
    (fun z => mul_nonneg C.le (squares_nonneg _ _ z)) 0 h x
  exact (squares_zero _ _ _).mp ((mul_eq_zero.mp W).resolve_left C.ne')

#print axioms jetPower_zero

end ADM

end EMKG.Full.Geometry.Charged.Jets
