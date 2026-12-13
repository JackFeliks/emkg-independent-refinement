import InitialScalarConstraint
import GaugeVelocity

/-! Periodic flat vacuum data whose first spatial harmonic-coordinate source is nonzero.
The coordinate metric is the local pullback by s ↦ ∫(2+sin(s))ds. -/
noncomputable section
namespace EMKG.Full.Geometry.GaugeExample
open Physical Matrix
open scoped Matrix ContDiff Real
set_option maxHeartbeats 2600000

def factor (s : ℝ) : ℝ := 2+Real.sin s

theorem factor_pos (s : ℝ) : 0 < factor s := by unfold factor; linarith [Real.neg_one_le_sin s]

def metric (z : SpaceTime) : Mat :=
  Matrix.diagonal (fun i : Axis => if i=0 then (factor (z.2 0))^2 else 1)

def config (z : SpaceTime) : V := packInitial (metric z,1,0)

def fields : Fields where
  X := config
  P _ := 0
  A _ _ := 0
  φ _ := 0
  E _ _ := 0
  p _ := 0

@[simp] theorem q_config (z : SpaceTime) : q (config z) = metric z :=
  q_packInitial _ (Matrix.diagonal_transpose _) _ _

theorem metric_positive (z : SpaceTime) : (metric z).PosDef :=
  Matrix.PosDef.diagonal (fun i => by split_ifs <;> first | exact sq_pos_of_pos (factor_pos _) | norm_num)

theorem config_smooth : ContDiff ℝ ∞ config := by
  apply packInitial.contDiff.comp
  apply ContDiff.prodMk _ contDiff_const
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  simp only [metric,Matrix.diagonal_apply]
  split_ifs <;> first | exact contDiff_const | unfold factor; fun_prop

theorem fields_regular : RegularFields fields :=
  ⟨config_smooth,contDiff_const,fun _ => contDiff_const,contDiff_const,fun _ => contDiff_const,
    contDiff_const,fun z => q_config z ▸ (metric_positive z).det_pos,fun _ => zero_lt_one⟩

theorem fields_periodic : PeriodicFields fields := by
  have P : FieldPeriodic config := by
    intro t x y hxy
    obtain ⟨k,hk⟩ := hxy 0
    simp [config,metric,factor,hk,Real.sin_add_int_mul_two_pi]
  exact ⟨P,fun _ _ _ _ => rfl,fun _ _ _ _ _ => rfl,fun _ _ _ _ => rfl,
    fun _ _ _ _ _ => rfl,fun _ _ _ _ => rfl⟩

private def x1L : SpaceTime →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.snd ℝ ℝ Spatial)

private theorem componentD {g : ℝ → ℝ} (z : SpaceTime) (i : Axis) {d : ℝ}
    (h : HasDerivAt g d (z.2 0)) :
    spatialD (fun z : SpaceTime => g (z.2 0)) z i = d * (if i=0 then 1 else 0) := by
  change (fderiv ℝ (g ∘ x1L) z) (direction i) = _
  rw [(h.hasFDerivAt.comp z x1L.hasFDerivAt).fderiv]
  simp [x1L,direction,Pi.single_apply,eq_comm,mul_comm]

private theorem constD {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] (v : B) (z : SpaceTime) (i : Axis) : spatialD (fun _ => v) z i = 0 := by
  simp [spatialD]

private theorem metricD (z : SpaceTime) (i a b : Axis) :
    spatialD (fun y => q (config y) a b) z i =
      if i=0 ∧ a=0 ∧ b=0 then 2*factor (z.2 0)*Real.cos (z.2 0) else 0 := by
  simp only [q_config,metric,Matrix.diagonal_apply]
  by_cases hab : a=b
  · subst b
    simp only [if_true]
    by_cases h : a=0
    · simp only [h,if_true,and_true]
      have D := componentD z i (((Real.hasDerivAt_sin (z.2 0)).const_add 2).pow 2)
      simpa [factor] using D
    · simp [h,constD]
  · have h : ¬ (i=0 ∧ a=0 ∧ b=0) := by rintro ⟨_,rfl,rfl⟩; exact hab rfl
    simp [hab,h,constD]

def singleConnection (k i j : Axis) (z : SpaceTime) : ℝ :=
  if k=0 ∧ i=0 ∧ j=0 then Real.cos (z.2 0)/factor (z.2 0) else 0

private theorem inv_metric (z : SpaceTime) :
    (metric z)⁻¹ = Matrix.diagonal (fun i : Axis => if i=0 then ((factor (z.2 0))^2)⁻¹ else 1) := by
  apply Matrix.inv_eq_right_inv
  rw [metric,Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases eq : i=j
  · subst j
    by_cases h : i=0 <;> simp [h,(factor_pos (z.2 0)).ne']
  · simp [eq]

theorem connection_value (k i j : Axis) (z : SpaceTime) :
    spatialLeviCivita config k i j z = singleConnection k i j z := by
  have ne := (factor_pos (z.2 0)).ne'
  unfold spatialLeviCivita
  simp only [metricD]
  simp only [Physical.inv,q_config,inv_metric,singleConnection]
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_apply]
  field_simp


private def logarithmicSlope (s : ℝ) : ℝ := Real.cos s / factor s

private theorem connectionD (k i j b : Axis) (z : SpaceTime) :
    spatialD (singleConnection k i j) z b =
      if k=0 ∧ i=0 ∧ j=0 ∧ b=0 then deriv logarithmicSlope (z.2 0) else 0 := by
  by_cases h : k=0 ∧ i=0 ∧ j=0
  · rcases h with ⟨rfl,rfl,rfl⟩
    have H (s : ℝ) : DifferentiableAt ℝ logarithmicSlope s :=
      Real.differentiableAt_cos.div ((differentiableAt_const (c := (2:ℝ))).add Real.differentiableAt_sin) (factor_pos s).ne'
    rw [show singleConnection 0 0 0 = fun y => logarithmicSlope (y.2 0) from rfl]
    have V := componentD z b (H _).hasDerivAt
    by_cases hb : b=0 <;> simpa [singleConnection,logarithmicSlope,hb] using V
  · have K : ¬(k=0 ∧ i=0 ∧ j=0 ∧ b=0) := fun c => h ⟨c.1,c.2.1,c.2.2.1⟩
    rw [show singleConnection k i j = fun _ => 0 by funext y; simp [singleConnection,h]]
    simp [K,constD]

theorem spatial_ricci_zero (i j : Axis) (z : SpaceTime) :
    spatialRicci (spatialLeviCivita config) i j z = 0 := by
  have E : spatialLeviCivita config = singleConnection := funext fun k => funext fun a => funext fun b =>
    funext (connection_value k a b)
  rw [E]
  simp only [spatialRicci,ricciProduct,connectionD]
  fin_cases i <;> fin_cases j <;> simp [singleConnection,Fin.sum_univ_succ]

theorem spatial_scalar_zero (z : SpaceTime) : spatialScalar config z = 0 := by
  simp [spatialScalar,spatial_ricci_zero]

theorem vacuum_scalar_constraint (κ e μ : ℝ) (z : SpaceTime) :
    scalarConstraint κ e μ fields 0 z = 0 := by
  simp [scalarConstraint,normalMatterEnergy,fields,spatial_scalar_zero,shape,
    constD,chargedD,Repair.Midpoint.Gauge.dot]

theorem vacuum_gauss (e : ℝ) (z : SpaceTime) : continuumGauss e fields z = 0 := by
  simp [continuumGauss,fields,constD,Repair.Midpoint.charge]

theorem source_value (z : SpaceTime) :
    (∑ j, ∑ k, Physical.inv (config z) j k * gamma (config z) (spatialD config z) 0 j k) =
      Real.cos (z.2 0) / (factor (z.2 0))^3 := by
  have E (j k : Axis) := (spatialLeviCivita_eq_gamma config config_smooth 0 j k z).symm.trans
    (connection_value 0 j k z)
  simp only [E,Physical.inv,q_config,inv_metric]
  simp [singleConnection,Fin.sum_univ_succ,Matrix.diagonal_apply]
  field_simp [ne_of_gt (factor_pos (z.2 0))]

theorem origin_source :
    (∑ j, ∑ k, Physical.inv (config 0) j k * gamma (config 0) (spatialD config 0) 0 j k) = 1/8 := by
  rw [source_value]
  norm_num [factor]

#print axioms spatial_ricci_zero
#print axioms vacuum_scalar_constraint
#print axioms origin_source


private theorem primary_zero (κ : ℝ) (X : V) : initialMomentum κ X 0 = 0 := by
  unfold initialMomentum admPi shape
  simp only [Matrix.zero_mul,Matrix.mul_zero,Matrix.trace_zero,zero_smul,sub_zero,smul_zero]
  exact packInitial.map_zero

theorem hamiltonian_shift_deriv (κ e μ : ℝ) (hκ : κ ≠ 0) :
    HasDerivAt (fun r => continuumDensity κ e μ (varyPrimary (fieldJet fields 0) r 0 (Pi.single 0 1)))
      (1/8) 0 := by
  let J := fieldJet fields 0
  have H := initial_shift_variation κ e μ J 0 hκ (fields_regular.det 0) (by simp)
    (primary_zero κ (config 0)).symm (shift_packInitial _ _ _) 
    (constant_lapse_spatial config config_smooth 0 1 (fun _ => rfl) 0) 0
  apply H.congr_deriv
  change (1:ℝ)^2 * _ = _
  rw [one_pow,one_mul]
  exact origin_source


/-- Momentum constraint of vacuum data with zero second fundamental form. The
mixed tensor inside the divergence is k^a_j - δ^a_j tr(k), identically zero here. -/
def vacuumMomentum (X : SpaceTime → V) (k : SpaceTime → Mat) (j : Axis) (z : SpaceTime) : ℝ :=
  let B := fun w => (q (X w))⁻¹ * k w
  let L := fun w => B w - (B w).trace • (1 : Mat)
  let Γ := spatialLeviCivita X
  ∑ a, (spatialD (fun w => L w a j) z a +
    ∑ b, (Γ a a b z * L z b j - Γ b a j z * L z a b))

theorem vacuum_momentum_constraint (j : Axis) (z : SpaceTime) :
    vacuumMomentum config 0 j z = 0 := by
  simp [vacuumMomentum,constD]

#print axioms hamiltonian_shift_deriv
#print axioms vacuum_momentum_constraint
end EMKG.Full.Geometry.GaugeExample
