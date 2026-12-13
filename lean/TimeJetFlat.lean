import TimeJetFormal
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! A flat change of scalar momentum preserves the electromagnetic Gauss
equation and every time jet. The scalar Hamiltonian velocity detects the
change at positive times. Two realizations can never both solve for a
positive interval when the initial scalar has nonzero first component. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Set Filter Physical Repair.Midpoint Repair.Midpoint.Gauge
open scoped ContDiff Topology RealInnerProductSpace
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000

private def pTest : OJet := (0,(0,(1,0)),0)

private def drift (e : ℝ) (j : OJet) :=
  ∑ i, shift j.1.1 i * (chargedD e (j.2.2.1.1 i) j.2.1.1 (j.2.2.2.1.2 i)).1

private theorem density_pTest (κ e μ : ℝ) (j : OJet) (r : ℝ) :
    continuumDensity κ e μ (j + r • pTest) = continuumDensity κ e μ j +
      r*(N j.1.1 * j.2.1.2.1 / vol j.1.1 + drift e j) + r*r*(N j.1.1/(2*vol j.1.1)) := by
  let w (i : Axis) := chargedD e (j.2.2.1.1 i) j.2.1.1 (j.2.2.2.1.2 i)
  let A (i : Axis) := ∑ k, j.2.2.1.2 k * j.2.2.2.2 i k
  have B : (∑ i, shift j.1.1 i * (A i + dot (j.2.1.2 + r • ((1,0):Plane)) (w i))) =
      (∑ i, shift j.1.1 i * (A i + dot j.2.1.2 (w i))) + r * drift e j := by
    unfold drift
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp [dot,w]
    ring
  unfold A w at B
  simp only [continuumDensity,pTest,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_zero,add_zero,B]
  simp only [dot,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem scalar_velocity_first (κ e μ : ℝ) {g : Fields} (hg : RegularFields g) (z : SpaceTime) :
    (flow κ e μ g z).2.1.2.1 = N (g.X z) * (g.p z).1 / vol (g.X z) +
      ∑ i, shift (g.X z) i * (chargedD e (g.A i z) (g.φ z) (spatialD g.φ z i)).1 := by
  let j := fieldJet g z
  let a := N j.1.1 * j.2.1.2.1 / vol j.1.1 + drift e j
  let b := N j.1.1 / (2 * vol j.1.1)
  have H := homogeneous_line_change _ _ pTest
    ((continuumDensity_smooth κ e μ g hg z).differentiableAt (by simp))
  have D : HasDerivAt (fun r : ℝ => continuumDensity κ e μ (j + r • pTest)) a 0 := by
    simp only [density_pTest]
    apply (((hasDerivAt_id' (0:ℝ)).mul_const a).const_add (continuumDensity κ e μ j) |>.fun_add
      (((hasDerivAt_id' (0:ℝ)).fun_mul (hasDerivAt_id' (0:ℝ))).mul_const b)).congr_deriv
    simp
  have E : odot (continuumFlux κ e μ g z) pTest = a := by
    rw [continuumFlux,represent_pair]
    exact H.unique D
  simp [odot,pTest,dot] at E
  exact E

def flatKick (g : Fields) : Fields :=
  { g with p := fun z => g.p z + expNegInvGlue z.1 • g.φ z }

variable {κ e μ : ℝ} {g b : Fields}

theorem flatKick_regular (hg : RegularFields g) : RegularFields (flatKick g) :=
  ⟨hg.X,hg.P,hg.A,hg.φ,hg.E,hg.p.add ((expNegInvGlue.contDiff.comp contDiff_fst).smul hg.φ),
    hg.det,hg.lapse⟩

theorem flatKick_periodic (hp : PeriodicFields g) : PeriodicFields (flatKick g) := by
  refine ⟨hp.X,hp.P,hp.A,hp.φ,hp.E,?_⟩
  intro t x y hxy
  simp only [flatKick,hp.p t x y hxy,hp.φ t x y hxy]

theorem flatKick_gauss (e : ℝ) (g : Fields) (z : SpaceTime) :
    continuumGauss e (flatKick g) z = continuumGauss e g z := by
  simp [flatKick,continuumGauss,charge]
  left
  ring

theorem flatKick_contact (hg : RegularFields g) (n : ℕ) :
    Contact n (fieldValue (flatKick g)) (fieldValue g) := by
  intro k _ x
  have eq (t : ℝ) (ht : t < 0) : fieldValue (flatKick g) =ᶠ[𝓝 (t,x)] fieldValue g := by
    have H : Tendsto (Prod.fst : SpaceTime → ℝ) (𝓝 (t,x)) (𝓝 t) := continuous_fst.continuousAt
    filter_upwards [H.eventually (gt_mem_nhds ht)] with z hz
    simp only [fieldValue,flatKick,expNegInvGlue.zero_of_nonpos hz.le,zero_smul,add_zero]
  have ex : EqOn (fun t => D k (fieldValue (flatKick g)) (t,x))
      (fun t => D k (fieldValue g) (t,x)) (Iio (0:ℝ)) :=
    fun t ht => (D_of_germ (eq t ht) k).self_of_nhds
  have C : Continuous (fun t : ℝ => (t,x)) := continuous_id.prodMk continuous_const
  have H := ex.closure ((smooth_D (field_smooth (flatKick_regular hg)) k).continuous.comp C)
    ((smooth_D (field_smooth hg) k).continuous.comp C)
  exact H (by rw [closure_Iio]; exact (le_refl (0:ℝ)) : (0:ℝ) ∈ closure (Iio (0:ℝ)))

theorem flatKick_velocity (κ e μ : ℝ) (hg : RegularFields g) (z : SpaceTime) :
    (flow κ e μ (flatKick g) z).2.1.2.1 - (flow κ e μ g z).2.1.2.1 =
      N (g.X z) * expNegInvGlue z.1 * (g.φ z).1 / vol (g.X z) := by
  rw [scalar_velocity_first κ e μ (flatKick_regular hg),scalar_velocity_first κ e μ hg]
  simp only [flatKick,Prod.fst_add,Prod.smul_fst,smul_eq_mul]
  ring

theorem flatKick_incompatible {T S : ℝ} (hg : RegularFields g) (hp : PeriodicFields g)
    (hφ : (g.φ (0,0)).1 = 1) (hT : 0 < T) (law : VariationalLaw κ e μ T g)
    (hS : 0 < S) : ¬ VariationalLaw κ e μ S (flatKick g) := by
  intro bad
  have C : Continuous (fun t : ℝ => (g.φ (t,0)).1) :=
    hg.φ.fst.continuous.comp (continuous_id.prodMk continuous_const)
  have P : ∀ᶠ t in 𝓝 (0:ℝ), 0 < (g.φ (t,0)).1 :=
    (C.tendsto 0).eventually (lt_mem_nhds (by rw [hφ]; norm_num : 0 < (g.φ (0,0)).1))
  obtain ⟨r,hr,K⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp (mem_nhdsWithin_of_mem_nhds P)
  let t := min r (min S T)
  have ht : 0 < t := lt_min hr (lt_min hS hT)
  have he : 0 < (g.φ (t,0)).1 := K ⟨ht.le,min_le_left _ _⟩
  have F := (variational_iff κ e μ g hg hp T).mp law t
    ⟨ht.le,(min_le_right _ _).trans (min_le_right _ _)⟩ 0
  have G := (variational_iff κ e μ _ (flatKick_regular hg) (flatKick_periodic hp) S).mp bad t
    ⟨ht.le,(min_le_right _ _).trans (min_le_left _ _)⟩ 0
  have eq : (flow κ e μ (flatKick g) (t,0)).2.1.2.1 = (flow κ e μ g (t,0)).2.1.2.1 :=
    (congrArg (fun u => u.2.1.2.1) G).symm.trans (congrArg (fun u => u.2.1.2.1) F)
  have H := flatKick_velocity κ e μ hg (t,0)
  rw [eq,sub_self] at H
  exact (div_pos (mul_pos (mul_pos (hg.lapse _) (expNegInvGlue.pos_of_pos ht)) he)
    (Real.sqrt_pos.mpr (hg.det _))).ne H

theorem flat_counterexample (h : ∀ n : ℕ, Approx κ e μ b n g)
    (hG : ∀ z, continuumGauss e g z = 0) (hφ : (b.φ (0,0)).1 = 1) :
    ∃ f : Fields, (∀ n : ℕ, Approx κ e μ b n f) ∧ (∀ z, continuumGauss e f z = 0) ∧
      ∀ T > 0, ¬ VariationalLaw κ e μ T f := by
  by_cases H : ∃ T > 0, VariationalLaw κ e μ T g
  · obtain ⟨T,hT,law⟩ := H
    have hg := (h 0).regular
    have hp := (h 0).periodic
    have start : (g.φ (0,0)).1 = 1 :=
      (congrArg (fun u => u.2.1.2.1) ((h 0).initial 0)).trans hφ
    exact ⟨flatKick g,fun n => (h n).transfer (flatKick_regular hg) (flatKick_periodic hp)
      (h 0).good (flatKick_contact hg (n+1)),fun z => (flatKick_gauss e g z).trans (hG z),
      fun _ hS => flatKick_incompatible hg hp start hT law hS⟩
  · exact ⟨g,h,hG,fun T hT law => H ⟨T,hT,law⟩⟩

#print axioms scalar_velocity_first
#print axioms flatKick_velocity
#print axioms flat_counterexample
end EMKG.Full.Geometry.Charged.Jets
