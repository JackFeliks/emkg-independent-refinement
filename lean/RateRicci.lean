import RateRicciCalc

/-! Linearization of the full spatial scalar curvature at a Euclidean trace.
Only the metric trace and its actual first time derivative are prescribed. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical Set Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

namespace RicciCalc
abbrev entry (k : SpaceTime → Mat) (i j : Axis) : Scalar := fun z => k z i j

def firstConnection (k : SpaceTime → Mat) (a i j : Axis) : Scalar := fun z =>
  dx (entry k j a) i z + dx (entry k i a) j z - dx (entry k i j) a z

def firstRicci (k : SpaceTime → Mat) (i j : Axis) : Scalar := fun z =>
  ∑ a, (dx (firstConnection k a i j) a z - dx (firstConnection k a i a) j z)

variable {f : Fields} {k : SpaceTime → Mat} (hf : RegularFields f)
    (flat : ∀ x : Spatial, q (f.X (0,x)) = 1)
    (hk : ∀ i j, ContDiff ℝ ∞ (fun z => k z i j))
    (vel : ∀ x : Spatial, ∀ i j, dt (fun z => q (f.X z) i j) (0,x) = 2*k (0,x) i j)

include flat in
private theorem inv_trace (i j : Axis) (x : Spatial) :
    inv (f.X (0,x)) i j = (1 : Mat) i j := by
  simp only [inv,flat]
  simp

include hf in
private theorem inv_smooth (i j : Axis) :
    ContDiff ℝ ∞ (fun z => inv (f.X z) i j) :=
  contDiff_iff_contDiffAt.mpr fun z => cd_inv hf.X.contDiffAt (hf.det z) i j

include hf flat hk vel

theorem metric_spatial_rate (i j a : Axis) :
    Variation (fun z => spatialD (fun p => q (f.X p) i j) z a)
      (fun z => 2 * dx (entry k i j) a z) := by
  have H : ContDiff ℝ ∞ (fun p => q (f.X p) i j) :=
    contDiff_iff_contDiffAt.mpr fun _ => cd_q hf.X.contDiffAt i j
  apply (spatial_variation H (contDiff_const.mul (hk i j))
    (c:=(1:Mat) i j) (fun x => by rw [flat]) (fun x => vel x i j) a).change_rate
  exact derivative_scale (hk i j) 2 a

theorem connection_variation (a i j : Axis) :
    Variation (spatialLeviCivita f.X a i j) (firstConnection k a i j) := by
  have D := metric_spatial_rate hf flat hk vel
  have H := Variation.sum fun b =>
    (((D j b i).add (D i b j)).sub (D i j b)).mul_left
      (inv_smooth hf a b) (inv_trace flat a b)
  apply H.half.change_rate
  intro z
  simp [Matrix.one_apply,firstConnection]
  ring

theorem ricci_variation (i j : Axis) :
    Variation (spatialRicci (spatialLeviCivita f.X) i j) (firstRicci k i j) := by
  have G := connection_variation hf flat hk vel
  have H := Variation.sum fun a =>
    (((G a i j).spatial a).sub ((G a i a).spatial j)).add
      (Variation.sum fun b => ((G a a b).product (G b i j)).sub ((G a j b).product (G b i a)))
  apply H.change_rate
  intro z
  simp only [firstRicci,Pi.zero_apply,sub_zero,Finset.sum_const_zero,add_zero]

theorem scalar_variation :
    Variation (spatialScalar f.X) (fun z => ∑ i, firstRicci k i i z) := by
  have H := Variation.sum fun i => Variation.sum fun j =>
    (ricci_variation hf flat hk vel i j).mul_left (inv_smooth hf i j) (inv_trace flat i j)
  apply H.change_rate
  intro z
  simp [Matrix.one_apply]

omit hf flat vel in
theorem ricci_diagonal (i : Axis) (z : SpaceTime) :
    firstRicci k i i z = ∑ j, (2 * dx (dx (entry k i j) i) j z -
      dx (dx (entry k i i) j) j z - dx (dx (entry k j j) i) i z) := by
  apply Finset.sum_congr rfl
  intro j _
  have K (a b c : Axis) : ContDiff ℝ ∞ (dx (entry k a b) c) := smooth_dx (hk a b) c
  unfold firstConnection
  rw [derivative_sub ((K i j i).add (K i j i)) (K i i j),
    derivative_add (K i j i) (K i j i),
    derivative_sub ((K j j i).add (K i j j)) (K i j j),derivative_add (K j j i) (K i j j)]
  ring

end RicciCalc
open RicciCalc
variable {f : Fields} {k : SpaceTime → Mat} (hf : RegularFields f)
    (flat : ∀ x : Spatial, q (f.X (0,x)) = 1)
    (hk : ∀ i j, ContDiff ℝ ∞ (fun z => k z i j))
    (vel : ∀ x : Spatial, ∀ i j, dt (fun z => q (f.X z) i j) (0,x) = 2*k (0,x) i j)

include hf flat hk vel in
theorem flat_spatialScalar_rate (x : Spatial) :
    dt (spatialScalar f.X) (0,x) =
      2 * ∑ i, ∑ j, (dx (dx (fun z => k z i j) i) j (0,x) -
        dx (dx (fun z => k z i i) j) j (0,x)) := by
  rw [(scalar_variation hf flat hk vel).rate]
  simp only [ricci_diagonal hk,Finset.sum_sub_distrib,← Finset.mul_sum]
  rw [Finset.sum_comm (f := fun i j : Axis => dx (dx (entry k j j) i) i (0,x))]
  ring

#print axioms flat_spatialScalar_rate
end EMKG.Full.Geometry.Charged.Jets.ADM
