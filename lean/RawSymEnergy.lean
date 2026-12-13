import RawSymForm
import WaveGrowth

/-! A symmetric system in paired form. The estimate permits a zeroth
order residual bounded in norm, as well as a pointwise linear source. -/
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

variable {T L : ℝ} {v : SpaceTime → State}

def Paired (H : Form) (F : Axis → Form) (L T : ℝ) (v : SpaceTime → State) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ x ∈ cube, let z := (t,x)
    H.B z (v z) (dt v z) ≤
      (∑ i, (F i).B z (v z) (dx v i z)) + L * ‖v z‖^2

def production (H : Form) (F : Axis → Form) (L : ℝ) (z : SpaceTime) (u : State) :=
  H.rate timeAxis z u - (∑ i, (F i).rate (direction i) z u) + 2 * (L * ‖u‖^2)

def Positive (H : Form) := ∀ z u, u ≠ 0 → 0 < H.B z u u

theorem production_bound (H : Form) (F : Axis → Form) (L T : ℝ) (hp : Positive H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ x ∈ cube, ∀ u,
      production H F L (t,x) u ≤ C * H.B (t,x) u u := by
  haveI : ProperSpace State := FiniteDimensional.proper ℝ State
  refine ADM.WaveEnergy.compact_bound (fun z u => H.B z u u) (production H F L)
    H.regular.continuous ?_ H.scale_diag ?_ (fun _ _ _ _ => hp _)
  · exact ((H.rate_continuous _).sub
      (continuous_finsetSum _ fun i _ => (F i).rate_continuous (direction i))).add
        (continuous_const.mul (continuous_const.mul (continuous_snd.norm.pow 2)))
  · intro z r u
    simp only [production,Form.rate_scale,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
      ← Finset.mul_sum]
    ring

theorem pointwise (H : Form) (F : Axis → Form) (hv : ContDiff ℝ ∞ v) (A : Paired H F L T v)
    (t : ℝ) (ht : t ∈ Icc 0 T) (x : Spatial) (hx : x ∈ cube) :
    dt (H.value v) (t,x) - (∑ i, dx ((F i).value v) i (t,x))
    ≤ production H F L (t,x) (v (t,x)) := by
  have B := A t ht x hx
  dsimp only [dt,dx,spatialD] at B
  simp only [dt,dx,spatialD,Form.chain _ hv,Finset.sum_add_distrib,← Finset.mul_sum,production]
  linarith only [B]

def Estimate (E : SpaceTime → ℝ) (T C : ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, deriv (spatialIntegral E) t ≤ C * spatialIntegral E t ∧
    spatialIntegral E t ≤ Real.exp (C*t) * spatialIntegral E 0

def Vanishes (v : SpaceTime → State) (T : ℝ) : Prop :=
  (∀ x, v (0,x) = 0) → ∀ t ∈ Icc 0 T, ∀ x, v (t,x) = 0

theorem uniform (H : Form) (F : Axis → Form) (L T : ℝ) (hp : Positive H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v, ContDiff ℝ ∞ v → FieldPeriodic v → Paired H F L T v →
      Estimate (H.value v) T C ∧ Vanishes v T := by
  obtain ⟨C,c,P⟩ := production_bound H F L T hp
  refine ⟨C,c,?_⟩
  intro u hu pu A
  have E := H.value_test hu pu
  have B i := (F i).value_test hu pu
  have D (t) (ht : t ∈ Icc 0 T) (x) (hx : x ∈ cube) :=
    (pointwise H F hu A t ht x hx).trans (P t ht x hx _)
  refine ⟨ADM.WaveEnergy.integrated_growth E B D,?_⟩
  have Z (z : SpaceTime) : H.B z 0 0 = 0 := by
    simpa only [zero_smul,zero_mul] using H.scale z 0 0 0
  intro I t ht x
  have W := ADM.WaveEnergy.periodic_zero E B D
    (by intro y; simp only [Form.value,I,Z]) (by
      intro r _ y
      unfold Form.value
      by_cases h : u (r,y) = 0
      · rw [h,Z]
      exact (hp _ _ h).le) t ht x
  by_contra h
  exact (hp _ _ h).ne' W

#print axioms uniform
end LinearEnergy
end EMKG.Full.Geometry.Charged.Jets.Hyper
