import ZeroSplit

/-! Time rescaling between the sum norm and the spacetime product norm.
The spatial gradient is an operator of norm at most one applied to the
Fréchet derivative. Pullback by the inverse time map costs at most an
exponential in the derivative order. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open scoped ContDiff
set_option maxHeartbeats 1500000

def dilate (a : ℝ) : Domain →L[ℝ] SpaceTime :=
  ((a • ContinuousLinearMap.fst ℝ ℝ Spatial).prod (ContinuousLinearMap.snd ℝ ℝ Spatial)).comp
    (WithLp.prodContinuousLinearEquiv 1 ℝ ℝ Spatial).toContinuousLinearMap

theorem dilate_apply (a : ℝ) (w : Domain) :
    dilate a w = (a*w.ofLp.1,w.ofLp.2) := rfl

@[simp] theorem dilate_Xinc (a : ℝ) (y : Spatial) : dilate a (Xinc y) = (0,y) := by
  simp [dilate_apply,Xinc_apply]

@[simp] theorem dilate_Taxis (a : ℝ) : dilate a Taxis = a • timeAxis := by
  simp [dilate_apply,Taxis,timeAxis]

def undilate (a : ℝ) : SpaceTime →L[ℝ] Domain :=
  (WithLp.prodContinuousLinearEquiv 1 ℝ ℝ Spatial).symm.toContinuousLinearMap.comp
    ((a⁻¹ • ContinuousLinearMap.fst ℝ ℝ Spatial).prod (ContinuousLinearMap.snd ℝ ℝ Spatial))

theorem undilate_apply (a : ℝ) (z : SpaceTime) :
    undilate a z = WithLp.toLp 1 (a⁻¹*z.1,z.2) := rfl

@[simp] theorem undilate_zero (a : ℝ) (y : Spatial) : undilate a (0,y) = Xinc y := by
  simp [undilate_apply,Xinc_apply]

theorem dilate_undilate {a : ℝ} (ha : a ≠ 0) (z : SpaceTime) :
    dilate a (undilate a z) = z := by
  simp [dilate_apply,undilate_apply,mul_inv_cancel_left₀ ha]

theorem undilate_bound {a : ℝ} (ha : 0 < a) : ‖undilate a‖ ≤ a⁻¹+1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro z
  rw [undilate_apply,WithLp.prod_norm_eq_of_L1]
  change ‖a⁻¹*z.1‖ + ‖z.2‖ ≤ _
  rw [norm_mul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha),add_mul,one_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (norm_fst_le z) (inv_nonneg.mpr ha.le))
    (norm_snd_le z)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

def gradD (u : Domain → V) (w : Domain) (i : Axis) :=
  fderiv ℝ u w (Xinc (Pi.single i 1))

theorem dilate_time {u : SpaceTime → V} (hu : ContDiff ℝ ∞ u) (a : ℝ) :
    (fun w => fderiv ℝ (u ∘ dilate a) w Taxis) = fun w => a • dt u (dilate a w) := by
  funext w
  rw [((hu.differentiable (by simp) _).hasFDerivAt.comp w (dilate a).hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply,dilate_Taxis,map_smul]
  rfl

theorem gradD_dilate {u : SpaceTime → V} (hu : ContDiff ℝ ∞ u) (a : ℝ) :
    gradD (u ∘ dilate a) = spatialD u ∘ dilate a := by
  funext w i
  rw [gradD,((hu.differentiable (by simp) _).hasFDerivAt.comp w (dilate a).hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply,dilate_Xinc]
  rfl

def gradRestriction : (Domain →L[ℝ] V) →L[ℝ] (Axis → V) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.apply ℝ V (Xinc (Pi.single i 1))

theorem gradRestriction_norm : ‖gradRestriction (V:=V)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
  intro L
  rw [one_mul]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  have E : ‖Xinc (Pi.single i 1)‖ = 1 := by rw [Xinc_norm,Pi.norm_single,norm_one]
  exact (L.le_opNorm _).trans_eq (by rw [E,mul_one])

theorem smooth_gradD {v : Domain → V} (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (gradD v) := by
  change ContDiff ℝ ∞ (gradRestriction ∘ fderiv ℝ v)
  exact (gradRestriction (V:=V)).contDiff.comp (contDiff_infty_iff_fderiv.mp hv).2

theorem gradD_bound {v : Domain → V} (hv : ContDiff ℝ ∞ v) (z : Domain) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (gradD v) z‖ ≤ ‖iteratedFDeriv ℝ (n+1) v z‖ := by
  have H := (contDiff_infty_iff_fderiv.mp hv).2
  have hn : (n : ℕ∞ω) ≤ ∞ := by exact_mod_cast (show (n : ℕ∞) ≤ ⊤ from le_top)
  change ‖iteratedFDeriv ℝ n (gradRestriction ∘ fderiv ℝ v) z‖ ≤ _
  rw [gradRestriction.iteratedFDeriv_comp_left H.contDiffAt hn,← norm_iteratedFDeriv_fderiv]
  exact (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) gradRestriction_norm)

theorem unscale_explicit {u : SpaceTime → V} (hu : ContDiff ℝ ∞ u) {a : ℝ} (ha : 0 < a)
    (n : ℕ) (y : Spatial) :
    ‖iteratedFDeriv ℝ n u (0,y)‖ ≤ (a⁻¹+1)^n *
      ‖iteratedFDeriv ℝ n (u ∘ dilate a) (Xinc y)‖ := by
  have E : (u ∘ dilate a) ∘ undilate a = u := by funext z; simp [dilate_undilate ha.ne']
  have hn : (n : ℕ∞ω) ≤ ∞ := by exact_mod_cast (show (n : ℕ∞) ≤ ⊤ from le_top)
  have S := hu.comp (dilate a).contDiff
  have K := (undilate a).iteratedFDeriv_comp_right S (0,y) hn
  rw [E,undilate_zero] at K
  rw [K,mul_comm]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (undilate_bound ha) n)
    (norm_nonneg _)

theorem unscale_bound {u : SpaceTime → V} (hu : ContDiff ℝ ∞ u) {a : ℝ} (ha : 0 < a) :
    ∃ K : ℝ, 0<K ∧ ∀ n y, ‖iteratedFDeriv ℝ n u (0,y)‖ ≤ K^n *
      ‖iteratedFDeriv ℝ n (u ∘ dilate a) (Xinc y)‖ :=
  ⟨a⁻¹+1,by positivity,unscale_explicit hu ha⟩

#print axioms dilate_time
#print axioms gradD_dilate
#print axioms gradD_bound
#print axioms unscale_bound
end EMKG.Full.Geometry.Charged.Jets
