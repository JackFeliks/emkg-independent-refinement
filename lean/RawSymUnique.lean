import RawSymDifference

/-! Smooth periodic uniqueness of the nonlinear projected system and,
for initially alternating magnetic data, the raw system. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Hyper
open Physical Finset Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {κ e μ : ℝ} {X : V}
open Set LinearEnergy
variable {T : ℝ} {v w : SpaceTime → State}

theorem ProjectedSystem.stability
    (A : ProjectedSystem κ e μ T v) (B : ProjectedSystem κ e μ T w) (hk : κ ≠ 0)
    (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) (pv : FieldPeriodic v) (pw : FieldPeriodic w)
    (av : ∀ z, (v z).1.1 ∈ admissibleConfigs)
    (aw : ∀ t ∈ Icc 0 T, ∀ x : Spatial, (w (t,x)).1.1 ∈ admissibleConfigs) :
    (∃ C : ℝ, 0 ≤ C ∧ LinearEnergy.Estimate
      (fun z => extendedMetric κ (v z).1.1 ((v-w) z) ((v-w) z)) T C) ∧ LinearEnergy.Vanishes (v-w) T := by
  let b : LinearEnergy.Chart κ :=
    ⟨fun z => (v z).1.1,hv.fst.fst,fun t x y h =>
      congrArg (fun u : State => u.1.1) (pv t x y h),av,hk⟩
  obtain ⟨M,K⟩ := projected_lipschitz κ e μ T hv hw (fun t _ x => av (t,x)) aw
  have P : b.Controlled M T (v-w) := by
    intro t ht x hx
    rw [residual_eq b hv hw (t,x) rfl (A t ht x) (B t ht x)]
    exact K t ht x hx
  have R : FieldPeriodic (v-w) := by
    intro t x y h
    exact congrArg₂ (· - ·) (pv t x y h) (pw t x y h)
  obtain ⟨C,c,J⟩ := b.estimate M T
  have H := J (v-w) (hv.sub hw) R P
  exact ⟨⟨C,c,H.1⟩,H.2⟩

theorem ProjectedSystem.unique
    (A : ProjectedSystem κ e μ T v) (B : ProjectedSystem κ e μ T w) (hk : κ ≠ 0)
    (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) (pv : FieldPeriodic v) (pw : FieldPeriodic w)
    (av : ∀ z, (v z).1.1 ∈ admissibleConfigs)
    (aw : ∀ t ∈ Icc 0 T, ∀ x : Spatial, (w (t,x)).1.1 ∈ admissibleConfigs)
    (eq : ∀ x : Spatial, v (0,x) = w (0,x)) :
    ∀ t ∈ Icc 0 T, ∀ x : Spatial, v (t,x) = w (t,x) := by
  have Z := (A.stability B hk hv hw pv pw av aw).2 (fun x => sub_eq_zero.mpr (eq x))
  exact fun t ht x => sub_eq_zero.mp (Z t ht x)

theorem RawSystem.unique
    (A : RawSystem κ e μ T v) (B : RawSystem κ e μ T w) (hk : κ ≠ 0)
    (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) (pv : FieldPeriodic v) (pw : FieldPeriodic w)
    (av : ∀ z, (v z).1.1 ∈ admissibleConfigs)
    (aw : ∀ t ∈ Icc 0 T, ∀ x : Spatial, (w (t,x)).1.1 ∈ admissibleConfigs)
    (eq : ∀ x : Spatial, v (0,x) = w (0,x))
    (sk : ∀ x : Spatial, ∀ i j, (v (0,x)).2.2.2.2.2 i j = -(v (0,x)).2.2.2.2.2 j i) :
    ∀ t ∈ Icc 0 T, ∀ x : Spatial, v (t,x) = w (t,x) := by
  have R := B.projected hw (by intro x; rw [← eq x]; exact sk x)
  exact (A.projected hv sk).unique R hk hv hw pv pw av aw eq

#print axioms ProjectedSystem.stability
#print axioms ProjectedSystem.unique
#print axioms RawSystem.unique
end EMKG.Full.Geometry.Charged.Jets.Hyper
