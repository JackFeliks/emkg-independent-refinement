import FluxBridgeLocal

/-! Hamilton's equations in the vector sector before lifting indices. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
open Physical ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open Set
open scoped Matrix ContDiff RealInnerProductSpace Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576
variable {κ e μ T : ℝ} {f : Fields}

namespace Maxwell

private def unit (i : Axis) : Spatial := fun j => if j=i then 1 else 0

theorem electric (κ e μ : ℝ) (hf : RegularFields f) (z : SpaceTime) (i : Axis) :
    (continuumFlux κ e μ f z).2.2.1.2 i = speed f i z := by
  have H := work κ e μ hf z 0 (unit i) 0
  simp [variation,odot,dot,raw,unit,mul_ite,ite_mul] at H
  rw [H,speed]
  ring

theorem current (κ e μ : ℝ) (hf : RegularFields f) (z : SpaceTime) (i : Axis) :
    (continuumFlux κ e μ f z).2.2.1.1 i = e * charge (kgFlux e f i z) (f.φ z) := by
  have H := work κ e μ hf z (unit i) 0 0
  simp [variation,odot,dot,raw,unit,mul_ite,ite_mul] at H
  rw [H]
  simp [kgFlux,normalScalarFlux,charge,Fin.sum_univ_three,volume]
  ring

theorem ordered (κ e μ : ℝ) (hf : RegularFields f) (z : SpaceTime) (i j : Axis) :
    (continuumFlux κ e μ f z).2.2.2.2 i j =
      dens f z / 2 * normalRaisedMagnetic f z i j + beta f i z * f.E j z := by
  have H := work κ e μ hf z 0 0 (fun k l => unit i k * unit j l)
  simp [variation,odot,dot,raw,unit,mul_ite] at H
  rw [H,dens]
  ring

theorem antisym (κ e μ : ℝ) (hf : RegularFields f) (z : SpaceTime) (i j : Axis) :
    (continuumFlux κ e μ f z).2.2.2.2 i j - (continuumFlux κ e μ f z).2.2.2.2 j i =
      flux f i j z := by
  have A : normalRaisedMagnetic f z j i = -normalRaisedMagnetic f z i j := by
    simp only [normalRaisedMagnetic,Finset.mul_sum,← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    unfold normalMagnetic
    ring
  rw [ordered κ e μ hf,ordered κ e μ hf,A,flux]
  ring

theorem flux_smooth (hf : RegularFields f) (i j : Axis) : ContDiff ℝ ∞ (flux f i j) := by
  have I (a b : Axis) : ContDiff ℝ ∞ (fun z => inv (f.X z) a b) :=
    contDiff_iff_contDiffAt.mpr fun z => cd_inv hf.X.contDiffAt (hf.det z) a b
  have B : ContDiff ℝ ∞ (fun z => normalRaisedMagnetic f z i j) :=
    ContDiff.sum fun k _ => (I i k).mul (ContDiff.sum fun l _ =>
      (I j l).mul ((smooth_dx (hf.A l) k).sub (smooth_dx (hf.A k) l)))
  exact (((dens_smooth hf).mul B).add ((beta_smooth hf i).mul (hf.E j))).sub
    ((beta_smooth hf j).mul (hf.E i))

theorem velocity {z : SpaceTime} (hf : RegularFields f)
    (A : timeField f z = flow κ e μ f z) (j : Axis) :
    dt (f.A j) z = speed f j z ∧ dt (f.E j) z =
      -(e * charge (kgFlux e f j z) (f.φ z) - ∑ i, spatialD (flux f i j) z i) := by
  have D (i : Axis) :
      (spatialD (continuumFlux κ e μ f) z i).2.2.2.2 i j -
        (spatialD (continuumFlux κ e μ f) z i).2.2.2.2 j i = spatialD (flux f i j) z i := by
    let g := continuumFlux κ e μ f
    have H := (Gowdy.line_derivative (continuumFlux_smooth κ e μ f hf) z
      (direction i)).snd.snd.snd.snd
    have K (a b : Axis) :
        HasDerivAt (fun r : ℝ => (g (z+r • direction i)).2.2.2.2 a b)
          ((spatialD g z i).2.2.2.2 a b) 0 :=
      hasDerivAt_pi.mp (hasDerivAt_pi.mp H a) b
    have L := (K i j).fun_sub (K j i)
    simp only [g,antisym κ e μ hf] at L
    exact L.unique (Gowdy.line_derivative (flux_smooth hf i j) z (direction i))
  refine ⟨(congrArg (fun u => u.2.1.1 j) A).trans (electric κ e μ hf z j),?_⟩
  apply (congrArg (fun u => u.2.2.1 j) A).trans
  simp only [flow,euler,current κ e μ hf,D]

#print axioms velocity
end Maxwell
end EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
