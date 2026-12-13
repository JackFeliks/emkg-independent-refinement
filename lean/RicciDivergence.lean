import ConstrainedLimit

/-! The divergence that relates an unintegrated spatial Ricci tensor
to a first-order gravitational density, before fixing the coefficients. -/
noncomputable section
namespace EMKG.Full.Geometry
open Set Finset
open scoped ContDiff
abbrev SpatialConnection := Axis → Axis → Axis → SpaceTime → ℝ
abbrev WeightField := Axis → Axis → SpaceTime → ℝ

def ricciProduct (Γ : SpatialConnection) (i j k : Axis) (z : SpaceTime) :=
  ∑ l, (Γ k k l z * Γ l i j z - Γ k j l z * Γ l i k z)

def spatialRicci (Γ : SpatialConnection) (i j : Axis) (z : SpaceTime) :=
  ∑ k, (spatialD (Γ k i j) z k - spatialD (Γ k i k) z j + ricciProduct Γ i j k z)

def weightedRicci (W : WeightField) (Γ : SpatialConnection) (z : SpaceTime) :=
  ∑ i, ∑ j, W i j z * spatialRicci Γ i j z

def firstOrderRicci (W : WeightField) (Γ : SpatialConnection) (z : SpaceTime) :=
  ∑ i, ∑ j, ∑ k, (Γ k i j z * spatialD (W i j) z k - Γ k i k z * spatialD (W i j) z j
    - W i j z * ricciProduct Γ i j k z)

def ricciBoundaryTerm (W : WeightField) (Γ : SpatialConnection) (i j k : Axis) (z : SpaceTime) :=
  spatialD (fun z => W i j z * Γ k i j z) z k -
  spatialD (fun z => W i j z * Γ k i k z) z j

def ricciBoundary (W : WeightField) (Γ : SpatialConnection) (z : SpaceTime) :=
  ∑ i, ∑ j, ∑ k, ricciBoundaryTerm W Γ i j k z

theorem spatialD_mul {F G : SpaceTime → ℝ} (hf : ContDiff ℝ ∞ F) (hg : ContDiff ℝ ∞ G)
    (z : SpaceTime) (i : Axis) :
    spatialD (fun z => F z * G z) z i = spatialD F z i * G z + F z * spatialD G z i := by
  simp only [spatialD, fderiv_fun_mul (hf.differentiable (by simp) z)
    (hg.differentiable (by simp) z), add_apply,
    smul_apply, smul_eq_mul]
  ring

theorem ricci_plus_firstOrder (W : WeightField) (Γ : SpatialConnection)
    (hw : ∀ i j, ContDiff ℝ ∞ (W i j)) (hg : ∀ k i j, ContDiff ℝ ∞ (Γ k i j)) (z : SpaceTime) :
    weightedRicci W Γ z + firstOrderRicci W Γ z = ricciBoundary W Γ z := by
  simp only [weightedRicci,firstOrderRicci,ricciBoundary,spatialRicci,mul_sum,← sum_add_distrib]
  repeat' apply sum_congr rfl <;> intro _ _
  rw [ricciBoundaryTerm,spatialD_mul (hw _ _) (hg _ _ _),spatialD_mul (hw _ _) (hg _ _ _)]
  ring

theorem weightedRicci_continuous (W : WeightField) (Γ : SpatialConnection)
    (hw : ∀ i j, ContDiff ℝ ∞ (W i j)) (hg : ∀ k i j, ContDiff ℝ ∞ (Γ k i j)) :
    Continuous (weightedRicci W Γ) := by
  have ds (k i j l : Axis) : Continuous (fun z => spatialD (Γ k i j) z l) :=
    (field_derivative_smooth (hg k i j) _).continuous
  unfold weightedRicci spatialRicci ricciProduct
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (hw i j).continuous.mul (continuous_finsetSum _ fun k _ =>
      ((ds k i j k).sub (ds k i k j)).add (continuous_finsetSum _ fun l _ =>
        ((hg k k l).continuous.mul (hg l i j).continuous).sub
          ((hg k j l).continuous.mul (hg l i k).continuous)))

theorem ricci_integral (W : WeightField) (Γ : SpatialConnection)
    (hw : ∀ i j, ContDiff ℝ ∞ (W i j)) (hg : ∀ k i j, ContDiff ℝ ∞ (Γ k i j))
    (pw : ∀ i j, FieldPeriodic (W i j)) (pg : ∀ k i j, FieldPeriodic (Γ k i j))
    (t : ℝ) : spatialIntegral (firstOrderRicci W Γ) t = -spatialIntegral (weightedRicci W Γ) t := by
  have hc (i j k : Axis) : Continuous (ricciBoundaryTerm W Γ i j k) :=
    ((field_derivative_smooth ((hw i j).mul (hg k i j)) _).continuous).sub
      (field_derivative_smooth ((hw i j).mul (hg k i k)) _).continuous
  have hz (i j k : Axis) : spatialIntegral (ricciBoundaryTerm W Γ i j k) t = 0 := by
    unfold ricciBoundaryTerm
    have c₁ : Continuous (fun z => spatialD (fun z => W i j z * Γ k i j z) z k) :=
      (field_derivative_smooth ((hw i j).mul (hg k i j)) _).continuous
    have c₂ : Continuous (fun z => spatialD (fun z => W i j z * Γ k i k z) z j) :=
      (field_derivative_smooth ((hw i j).mul (hg k i k)) _).continuous
    rw [spatialIntegral_sub c₁ c₂,
      spatialIntegral_spatialD _ ((hw _ _).mul (hg _ _ _))
        (fun a x y H => congrArg₂ (· * ·) (pw _ _ a x y H) (pg _ _ _ a x y H)),
      spatialIntegral_spatialD _ ((hw _ _).mul (hg _ _ _))
        (fun a x y H => congrArg₂ (· * ·) (pw _ _ a x y H) (pg _ _ _ a x y H)),sub_self]
  have bd : Continuous (ricciBoundary W Γ) := continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun k _ => hc i j k
  have zero : spatialIntegral (ricciBoundary W Γ) t = 0 := by
    unfold ricciBoundary
    rw [spatialIntegral_sum _ (fun i => continuous_finsetSum _ fun j _ =>
      continuous_finsetSum _ fun k _ => hc i j k)]
    simp only [spatialIntegral_sum _ (fun j => continuous_finsetSum _ fun k _ => hc _ j k),
      spatialIntegral_sum _ (fun k => hc _ _ k),hz,sum_const_zero]
  have eq : firstOrderRicci W Γ = fun z => ricciBoundary W Γ z - weightedRicci W Γ z := by
    funext z
    linarith only [ricci_plus_firstOrder W Γ hw hg z]
  rw [eq,spatialIntegral_sub bd (weightedRicci_continuous W Γ hw hg),zero,zero_sub]

end EMKG.Full.Geometry
