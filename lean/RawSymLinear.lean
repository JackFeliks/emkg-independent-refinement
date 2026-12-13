import RawSymEnergy
import RawSymCompact
import RawSmoothOperator

/-! A linear estimate for the actual projected principal matrices.
The constant is uniform over all lower-order errors bounded by M
times the state norm on the compact slab. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Hyper
open Physical Finset Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {κ e μ : ℝ} {X : V}
open Set
namespace LinearEnergy

variable {T M : ℝ} {v : SpaceTime → State}

theorem Form.sum (H : Form) (z : SpaceTime) (u : State) (v : Axis → State) :
    H.B z u (∑ i, v i) = ∑ i, H.B z u (v i) := by
  let L : State →ₗ[ℝ] ℝ :=
    { toFun := H.B z u
      map_add' := H.add z u
      map_smul' := fun r w => H.scale z u r w }
  exact map_sum L v univ

theorem Form.young (H : Form) (hp : Positive H) (z : SpaceTime) (u v : State) :
    2 * H.B z u v ≤ H.B z u u + H.B z v v := by
  have P : 0 ≤ H.B z (u+(-1:ℝ) • v) (u+(-1:ℝ) • v) := by
    by_cases h : u + (-1:ℝ) • v = 0
    · rw [h]
      have Z : H.B z 0 0 = 0 := by simpa only [zero_smul,zero_mul] using H.scale z 0 0 0
      rw [Z]
    exact (hp _ _ h).le
  rw [H.add_left,H.add,H.scale,H.scale_left,H.add,H.scale,H.symmetric z v u] at P
  linarith only [P]

structure Chart (κ : ℝ) where
  config : SpaceTime → V
  regular : ContDiff ℝ ∞ config
  periodic : FieldPeriodic config
  chart : ∀ z, config z ∈ admissibleConfigs
  nonzero : κ ≠ 0

namespace Chart

variable (b : Chart κ)

def metric : Form where
  B z := extendedMetric κ (b.config z)
  regular := contDiff_iff_contDiffAt.mpr fun w =>
    extendedMetric_cd κ (b.regular.contDiffAt.comp w contDiffAt_fst)
      (b.chart w.1) contDiffAt_snd contDiffAt_snd
  periodic := fun u v t x y h =>
    congrArg (fun X => extendedMetric κ X u v) (b.periodic t x y h)
  symmetric z := extendedMetric_symm κ (b.config z)
  add z := extendedMetric_add κ (b.config z)
  scale z u r := extendedMetric_smul κ (b.config z) r u

theorem positive : Positive b.metric := fun z =>
  extendedMetric_pos b.nonzero (b.chart z).1 (b.chart z).2.1 (b.chart z).2.2

def axis (i : Axis) (z : SpaceTime) := projectedMatrix κ (b.config z) (Pi.single i 1)

theorem adjoint (i : Axis) (z : SpaceTime) (u v : State) :
    b.metric.B z (b.axis i z u) v = b.metric.B z u (b.axis i z v) :=
  extendedMetric_matrix b.nonzero (b.chart z).1 (b.chart z).2.1 _ _ _

def flux (i : Axis) : Form where
  B z u v := b.metric.B z (b.axis i z u) v
  regular := by
    refine contDiff_iff_contDiffAt.mpr fun w => ?_
    have C := b.regular.contDiffAt.comp w contDiffAt_fst
    have J := projectedMatrix_smooth κ (b.chart w.1) (Pi.single i 1) w.2
    have Y := J.comp w (C.prodMk contDiffAt_snd)
    exact extendedMetric_cd κ C (b.chart w.1) Y contDiffAt_snd
  periodic := fun u v t x y h =>
    congrArg (fun X => extendedMetric κ X (projectedMatrix κ X (Pi.single i 1) u) v)
      (b.periodic t x y h)
  symmetric z u v := (b.adjoint i z u v).trans (b.metric.symmetric z _ _)
  add z u := b.metric.add z (b.axis i z u)
  scale z u := b.metric.scale z (b.axis i z u)

def residual (v : SpaceTime → State) (z : SpaceTime) :=
  dt v z - ∑ i, b.axis i z (dx v i z)

def Controlled (M T : ℝ) (v : SpaceTime → State) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ x ∈ cube, ‖b.residual v (t,x)‖ ≤ M * ‖v (t,x)‖

theorem paired (M T : ℝ) :
    ∃ L, ∀ u, b.Controlled M T u → Paired b.metric b.flux L T u := by
  let K := b.config '' (Icc 0 T ×ˢ cube)
  have hc : IsCompact K :=
    (isCompact_Icc.prod (isCompact_Icc (α:=Spatial))).image b.regular.continuous
  have ha : K ⊆ admissibleConfigs := by
    rintro _ ⟨z,_,rfl⟩
    exact b.chart z
  obtain ⟨_,C,_,hC,H⟩ := extendedMetric_compact b.nonzero hc ha
  refine ⟨C*(1+M^2)/2,?_⟩
  intro u U t ht x hx
  let z : SpaceTime := (t,x)
  have hz : b.config z ∈ K := ⟨z,⟨ht,hx⟩,rfl⟩
  have W (p : State) : b.metric.B z p p ≤ C * ‖p‖^2 := (H _ hz _).2
  have E := (W (b.residual u z)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (U t ht x hx) 2) hC.le)
  have P := (b.metric.young b.positive z (u z) (b.residual u z)).trans (add_le_add (W _) E)
  have A : b.metric.B z (u z) (dt u z) =
      (∑ i, (b.flux i).B z (u z) (dx u i z)) + b.metric.B z (u z) (b.residual u z) := by
    have R : dt u z = (∑ i, b.axis i z (dx u i z)) + b.residual u z :=
      (add_sub_cancel _ _).symm
    conv => lhs; rw [R,b.metric.add,b.metric.sum]
    simp only [flux,b.adjoint,residual]
  change b.metric.B z (u z) (dt u z) ≤ _ + _ * ‖u z‖^2
  rw [A,add_le_add_iff_left]
  change 2 * b.metric.B z (u z) (b.residual u z) ≤ C * ‖u z‖ ^ 2 + C * (M * ‖u z‖) ^ 2 at P
  linarith only [P]

theorem estimate (M T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u, ContDiff ℝ ∞ u → FieldPeriodic u → b.Controlled M T u →
       Estimate (b.metric.value u) T C ∧ Vanishes u T := by
  obtain ⟨L,P⟩ := b.paired M T
  obtain ⟨C,c,H⟩ := uniform b.metric b.flux L T b.positive
  exact ⟨C,c,fun u hu pu U => H u hu pu (P u U)⟩

#print axioms estimate
end Chart
end LinearEnergy
end EMKG.Full.Geometry.Charged.Jets.Hyper
