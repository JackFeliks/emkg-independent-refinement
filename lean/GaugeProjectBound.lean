import GaugeProject

/-! Uniform control of the full Hamiltonian density variation under
erasure of the primary momenta. The interpolation leaves X fixed, so the
entire segment stays in the smooth domain. The test itself is unrestricted
in the ten gravitational coordinates and in all matter coordinates. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Set Physical
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {f : Fields}

theorem momentum_diff_sq (f : Fields) (z : SpaceTime) :
    ‖f.P z - (erase f).P z‖^2 = squares (πN f) (πB f) z := by
  have E := erase_primary f z
  have S : shift ((erase f).P z) = 0 := funext E.2
  rw [← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,inner_sub_right]
  simp only [← pair_jet,Repair.Frame.pair_formula,tensor_jet,shift_jet,lapse_jet,
    erase_q,E.1,S,Pi.zero_apply,zero_mul,mul_zero,add_zero,
    squares,πN,πB,dotProduct,Fin.sum_univ_three]
  ring

theorem jet_diff_sq (f : Fields) (z : SpaceTime) :
    ‖fieldJet f z - fieldJet (erase f) z‖^2 = squares (πN f) (πB f) z := by
  have E : fieldJet f z - fieldJet (erase f) z =
      ((0,f.P z - (erase f).P z,0,0),0) := by
    simp only [fieldJet,erase,Prod.mk_sub_mk,sub_self]
    rfl
  rw [E,← momentum_diff_sq]
  simp [Prod.norm_def]

private def path (f : Fields) (y : ℝ × SpaceTime) : OJet :=
  fieldJet (erase f) y.2 + y.1 • (fieldJet f y.2 - fieldJet (erase f) y.2)

private theorem path_continuous (hf : RegularFields f) : Continuous (path f) := by
  have F := (fieldJet_continuous f hf).comp (continuous_snd (X:=ℝ))
  have G := (fieldJet_continuous (erase f) (erase_regular hf)).comp (continuous_snd (X:=ℝ))
  exact G.add (continuous_fst.smul (F.sub G))

private theorem path_smooth (κ e μ : ℝ) (hf : RegularFields f) (y : ℝ × SpaceTime) :
    ContDiffAt ℝ ∞ (fderiv ℝ (continuumDensity κ e μ)) (path f y) := by
  have X : (identify (path f y)).1.1 = f.X y.2 := by
    change f.X y.2 + y.1 • (f.X y.2 - f.X y.2) = f.X y.2
    rw [sub_self,smul_zero,add_zero]
  have A : ContDiffAt ℝ ∞ (continuumDensity κ e μ) (path f y) := by
    rw [density_zero]
    exact (oDensity_smooth κ e μ 0 (identify (path f y))
      (by rw [X]; exact hf.det _) (by rw [X]; exact hf.lapse _)).comp _ identify.contDiff.contDiffAt
  exact A.fderiv_right (by simp)

theorem flux_gradient_bound (κ e μ : ℝ) (hf : RegularFields f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Icc (0:ℝ) 1 ×ˢ cube,
      ‖fderiv ℝ (continuumDensity κ e μ) (fieldJet f z) -
        fderiv ℝ (continuumDensity κ e μ) (fieldJet (erase f) z)‖ ≤
      C * ‖fieldJet f z - fieldJet (erase f) z‖ := by
  let G := fderiv ℝ (continuumDensity κ e μ)
  have K : IsCompact (Icc (0:ℝ) 1 ×ˢ (Icc (0:ℝ) 1 ×ˢ cube)) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have U : Continuous (fun y => fderiv ℝ G (path f y)) :=
    continuous_iff_continuousAt.mpr fun y =>
      ((path_smooth κ e μ hf y).fderiv_right (m:=∞) (by simp)).continuousAt.comp
        (path_continuous hf).continuousAt
  have V : Continuous (fun y => ‖fderiv ℝ G (path f y)‖) :=
    (continuous_norm (E:=OJet →L[ℝ] OJet →L[ℝ] ℝ)).comp U
  obtain ⟨C,B⟩ := K.exists_bound_of_continuousOn V.continuousOn
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro z hz
  have E (w : OJet) (hw : w ∈ segment ℝ (fieldJet (erase f) z) (fieldJet f z)) :
      DifferentiableAt ℝ G w ∧ ‖fderiv ℝ G w‖ ≤ max C 0 := by
    rw [segment_eq_image'] at hw
    obtain ⟨r,hr,rfl⟩ := hw
    have H := B (r,z) ⟨hr,hz⟩
    rw [Real.norm_eq_abs] at H
    exact ⟨(path_smooth κ e μ hf (r,z)).differentiableAt (by simp),
      (le_abs_self _).trans (H.trans (le_max_left _ _))⟩
  exact (convex_segment _ _).norm_image_sub_le_of_norm_fderiv_le
    (fun w hw => (E w hw).1) (fun w hw => (E w hw).2)
    (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)

theorem flux_square (κ e μ : ℝ) (hf : RegularFields f) {u : Fields}
    (hu : ContDiff ℝ ∞ (fieldValue u)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ cube,
      (odot (continuumFlux κ e μ f (t,x)) (fieldJet u (t,x)) -
       odot (continuumFlux κ e μ (erase f) (t,x)) (fieldJet u (t,x)))^2 ≤
        C * squares (πN f) (πB f) (t,x) := by
  obtain ⟨C,hC,B⟩ := flux_gradient_bound κ e μ hf
  have K : IsCompact (Icc (0:ℝ) 1 ×ˢ cube) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨L,Q⟩ := K.exists_bound_of_continuousOn (testJet_continuous u hu).continuousOn
  refine ⟨(C*L)^2,sq_nonneg _,?_⟩
  intro t ht x hx
  let z : SpaceTime := (t,x)
  let A := fderiv ℝ (continuumDensity κ e μ) (fieldJet f z) -
    fderiv ℝ (continuumDensity κ e μ) (fieldJet (erase f) z)
  have H : ‖A (fieldJet u z)‖ ≤ C*L*‖fieldJet f z - fieldJet (erase f) z‖ := by
    rw [mul_right_comm C L]
    exact (A.le_opNorm _).trans (mul_le_mul (B z ⟨ht,hx⟩) (Q z ⟨ht,hx⟩)
      (norm_nonneg _) (mul_nonneg hC (norm_nonneg _)))
  rw [continuumFlux,continuumFlux,represent_pair,represent_pair,← jet_diff_sq,← mul_pow]
  change (A (fieldJet u z))^2 ≤ _
  rw [← sq_abs,← Real.norm_eq_abs]
  exact pow_le_pow_left₀ (norm_nonneg _) H _

#print axioms jet_diff_sq
#print axioms flux_gradient_bound
#print axioms flux_square
end EMKG.Full.Geometry.Charged.Jets.ADM
