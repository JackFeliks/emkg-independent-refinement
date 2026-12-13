import RawSymLinear
import RawSmooth
import RawSymSystem

/-! Difference estimate with a frozen derivative array. Compactness
is used on a union of two graphs, with no interpolation in the
configuration space and no convexity requirement. -/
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

variable {T : ℝ} {v w : SpaceTime → State}

theorem projected_lipschitz (κ e μ T : ℝ)
    (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w)
    (av : ∀ t ∈ Icc 0 T, ∀ x : Spatial, (v (t,x)).1.1 ∈ admissibleConfigs)
    (aw : ∀ t ∈ Icc 0 T, ∀ x : Spatial, (w (t,x)).1.1 ∈ admissibleConfigs) :
    ∃ M : ℝ, ∀ t ∈ Icc 0 T, ∀ x ∈ cube, let z := (t,x)
      ‖projectedRHS κ e μ (v z) (spatialD w z) -
        projectedRHS κ e μ (w z) (spatialD w z)‖ ≤ M * ‖v z - w z‖ := by
  let G := fun z => (v z,spatialD w z)
  let H := fun z => (w z,spatialD w z)
  let U := Icc 0 T ×ˢ cube
  let K := (G '' U) ∪ (H '' U)
  have hc : IsCompact U := isCompact_Icc.prod (isCompact_Icc (α:=Spatial))
  have C : IsCompact K :=
    (hc.image (hv.continuous.prodMk (smooth_spatial hw).continuous)).union
      (hc.image (hw.continuous.prodMk (smooth_spatial hw).continuous))
  have D (p : State × (Axis → State)) (h : p ∈ K) : p.1.1.1 ∈ admissibleConfigs := by
    rcases h with ⟨z,hz,rfl⟩ | ⟨z,hz,rfl⟩
    · exact av z.1 hz.1 z.2
    · exact aw z.1 hz.1 z.2
  let F := fun p : State × (Axis → State) => projectedRHS κ e μ p.1 p.2
  have P : LocallyLipschitzOn K F := by
    intro p hp
    have A : ContDiffAt ℝ 1 F p := (projectedRHS_smooth κ e μ (D p hp) p.2).of_le (by simp)
    obtain ⟨M,S,hS,B⟩ := A.exists_lipschitzOnWith
    exact ⟨M,S,mem_nhdsWithin_of_mem_nhds hS,B⟩
  obtain ⟨M,B⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact C P
  refine ⟨M,?_⟩
  intro t ht x hx
  have h : (t,x) ∈ U := ⟨ht,hx⟩
  have A := B.dist_le_mul (G (t,x)) (Or.inl ⟨_,h,rfl⟩) (H (t,x)) (Or.inr ⟨_,h,rfl⟩)
  have Q : dist (G (t,x)) (H (t,x)) = dist (v (t,x)) (w (t,x)) := by
    rw [Prod.dist_eq]
    exact max_eq_left (le_trans (dist_self _).le dist_nonneg)
  rw [Q,dist_eq_norm,dist_eq_norm] at A
  exact A

theorem principal_sub (κ e μ : ℝ) (s : State) (A B : Axis → State) :
    projectedRHS κ e μ s A - (∑ i, projectedMatrix κ s.1.1 (Pi.single i 1) (A i - B i)) =
      projectedRHS κ e μ s B := by
  have D (i : Axis) : projectedMatrix κ s.1.1 (Pi.single i 1) (A i - B i) =
      projectedMatrix κ s.1.1 (Pi.single i 1) (A i) -
      projectedMatrix κ s.1.1 (Pi.single i 1) (B i) :=
    map_sub (symbolLinear κ s.1.1 (Pi.single i 1)) (A i) (B i)
  simp only [projected_split,D,sum_sub_distrib]
  abel

theorem residual_eq (b : Chart κ) (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w)
    (z : SpaceTime) (a : b.config z = (v z).1.1)
    (A : dt v z = projectedRHS κ e μ (v z) (spatialD v z))
    (B : dt w z = projectedRHS κ e μ (w z) (spatialD w z)) :
    b.residual (v-w) z = projectedRHS κ e μ (v z) (spatialD w z) -
      projectedRHS κ e μ (w z) (spatialD w z) := by
  have D (p : SpaceTime) : fderiv ℝ (v-w) z p = fderiv ℝ v z p - fderiv ℝ w z p :=
    (Gowdy.line_derivative (hv.sub hw) z p).unique
      ((Gowdy.line_derivative hv z p).fun_sub (Gowdy.line_derivative hw z p))
  have d : dt (v-w) z = dt v z - dt w z := D timeAxis
  have X (i : Axis) : dx (v-w) i z = spatialD v z i - spatialD w z i := D (direction i)
  simp only [Chart.residual,d,A,B,Chart.axis,a,X]
  rw [sub_right_comm,principal_sub]

#print axioms projected_lipschitz
#print axioms residual_eq
end LinearEnergy
end EMKG.Full.Geometry.Charged.Jets.Hyper
