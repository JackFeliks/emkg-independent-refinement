import TorusTower

/-! Regularity of the ultralimit is bootstrapped jointly at every order,
using the spatial tower of the actual nonlinear equation. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Torus
open Set Filter
open scoped ContDiff Topology Real
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 24576
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {n : ℕ} {Ω : Set E} {H : E → E → E → ℝ} {A : E → Axis → E → E} {g : E → E}
variable {r : ℝ} {K : Set E} {d : Spatial → E}
open SmoothLimit Metric
variable [FiniteDimensional ℝ E] {u v : Family E}

theorem Grids.joint (U : Grids r K A g d u) (P : Symmetrized Ω H A g)
    (hi : K ⊆ Ω) (w : List Axis) (z : SpaceTime) (hz : z ∈ strip r) :
    HasFDerivAt (hierarchy u w) (totalD (hierarchy (rate A g u) w z)
      (fun i => hierarchy u (i::w) z)) z := by
  obtain ⟨C,p,D⟩ := (U.bounded.derivGrid w).taylor
  exact Torus.joint (f:=hierarchy u w) (W:=fun i => hierarchy u (i::w))
    (t:=z.1) (x:=z.2) hz (U.time_derivative P hi w hz z.2)
    (fun i => (U.time (i::w)).cont (U.bounded.derivGrid _) hz z.2)
    p.le (fun s hs y => D s (Ioo_subset_Icc_self hs) z.2 y)

theorem Grids.rate_level (U : Grids r K A g d u) (P : Symmetrized Ω H A g)
    (hi : K ⊆ Ω) {k : ℕ} (C : Level r k (hierarchy u)) :
    Level r k (hierarchy (rate A g u)) := by
  let G := fun p : E × (Axis → E) =>
    g p.1 + ∑ i, principalCLM P i p.1 (p.2 i)
  intro w
  refine U.speeds.tower.transfer w U.bounded.tower.input C.input G ?_ ?_
  · intro z hz
    have H := hi (U.in_range (Ioo_subset_Icc_self hz) z.2)
    let a : E × (Axis → E) := (hierarchy u [] z,fun i => hierarchy u ([]++[i]) z)
    have N : Ω ∈ 𝓝 a.1 := P.domain.mem_nhds H
    have X : ContDiffAt ℝ ∞ (@Prod.fst E (Axis → E)) a := contDiffAt_fst
    apply ((P.smoothg.contDiffAt N).comp a X).add
    apply ContDiffAt.sum
    intro i _
    exact (((principalCLM_smooth P i).contDiffAt N).comp a X).clm_apply
      (contDiffAt_pi.mp contDiffAt_snd i)
  · intro z hz
    have H := hi (U.in_range (Ioo_subset_Icc_self hz) z.2)
    change out (rate A g u) z = g (out u z) + ∑ i, principalCLM P i (out u z) (out (front i u) z)
    simp only [U.rate_eq P hi (t:=z.1) hz z.2,continuum,principalCLM_apply P H]

theorem Grids.level (U : Grids r K A g d u) (P : Symmetrized Ω H A g)
    (hi : K ⊆ Ω) (k : ℕ) : Level r k (hierarchy u) := by
  induction k with
  | zero =>
    intro w z hz
    simpa only [Nat.cast_zero,contDiffAt_zero] using
      (show ContDiffAt ℝ 0 (hierarchy u w) z from
        contDiffAt_zero.mpr (by
          refine ⟨strip r,(strip_open r).mem_nhds hz,?_⟩
          exact fun y hy => (U.joint P hi w y hy).continuousAt.continuousWithinAt))
  | succ k ih =>
    intro w z hz
    rw [Nat.cast_succ,contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨fun y => totalD (hierarchy (rate A g u) w y) (fun i => hierarchy u (i::w) y),
      ⟨strip r,(strip_open r).mem_nhds hz,U.joint P hi w⟩,?_⟩
    have D := U.rate_level P hi ih w z hz
    have X : ContDiffAt ℝ k (fun y i => hierarchy u (i::w) y) z :=
      contDiffAt_pi.mpr fun i => ih (i::w) z hz
    exact (contDiff_infty.mp totalD_smooth k).contDiffAt.comp z (D.prodMk X)

theorem Grids.smooth (U : Grids r K A g d u) (P : Symmetrized Ω H A g)
    (hi : K ⊆ Ω) (z : SpaceTime) (hz : z ∈ strip r) :
    ContDiffAt ℝ ∞ (out u) z := contDiffAt_infty.mpr fun k => U.level P hi k [] z hz

theorem Grids.solve (U : Grids r K A g d u) (P : Symmetrized Ω H A g)
    (hi : K ⊆ Ω) (t : ℝ) (ht : t ∈ Ioo (-r) r) (x : Spatial) :
    dt (out u) (t,x) = g (out u (t,x)) +
      ∑ i, A (out u (t,x)) i (spatialD (out u) (t,x) i) := by
  have H : fderiv ℝ (out u) (t,x) =
      totalD (out (rate A g u) (t,x)) (fun i => out (front i u) (t,x)) :=
    (U.joint P hi [] (t,x) ht).fderiv
  have V (i : Axis) : spatialD (out u) (t,x) i = out (front i u) (t,x) := by
    rw [spatialD,H,totalD_apply,direction,Finset.sum_eq_single i]
    · simp
    · intro j _ h; simp [Pi.single_eq_of_ne h]
    · simp
  simp only [dt,H,totalD_apply,timeAxis,Pi.zero_apply,zero_smul,one_smul,
    Finset.sum_const_zero,add_zero,U.rate_eq P hi ht x,continuum,V]

#print axioms Grids.smooth
#print axioms Grids.solve
end EMKG.Full.Geometry.Charged.Jets.Torus
