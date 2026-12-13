import RateMomentumBase
import RateMomentumCancel

/-! Initial gravitational momentum variation, including the spatial
derivatives of the metric velocity and of the mixed tensor momentum.
The initial metric is Euclidean, its velocity is spatially variable. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical Finset
open scoped Matrix ContDiff
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

namespace RateM

variable {f : Fields}

theorem shape_smooth (d : MagneticData) (i j : Axis) :
    ContDiff ℝ ∞ (fun z => d.secondForm 1 2 1 z i j) := by
  have x : ContDiff ℝ ∞ (fun z : SpaceTime => z.2 0) := by fun_prop
  fin_cases i <;> fin_cases j
  · exact (d.smooth_longitudinal 1 2 1).comp x
  · exact (d.smooth_offDiag 1).comp x
  · exact contDiff_const
  · exact (d.smooth_offDiag 1).comp x
  all_goals exact contDiff_const

theorem momentum_value (d : MagneticData) (z : SpaceTime) :
    let l := 1/2-d.longitudinal 1 2 1 (z.2 0)
    let o := d.offDiag 1 (z.2 0)
    q ((d.fields 1 2 1).P z) = !![1,o,0; o,l,0; 0,0,l] := by
  have A : (d.fields 1 2 1).P z = initialMomentum 1 ((d.fields 1 2 1).X z)
      (d.secondForm 1 2 1 z) := rfl
  dsimp only
  rw [A,initialMomentum_geometric _ _ _ (d.symmetric 1 2 1 z)]
  simp only [admPi,shape,d.metric_value,d.volume_value,show (1:Mat)⁻¹ = 1 by simp,
    Matrix.one_mul,Matrix.mul_one,one_div,inv_one,one_smul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [MagneticData.secondForm,MagneticData.shapeMatrix,Matrix.trace,Fin.sum_univ_three] <;> ring

private theorem factor (d : MagneticData) (x : ℝ) :
    2 * deriv (d.longitudinal 1 2 1) x + 4 * d.offDiag 1 x * deriv (d.offDiag 1) x =
      -deriv (d.energy 2 1) x := by
  have U := ((energy_smooth d).differentiable (by simp) x).hasDerivAt
  have J := ((d.smooth_offDiag 1).differentiable (by simp) x).hasDerivAt
  have h : deriv (d.longitudinal 1 2 1) x = _ :=
    (((U.const_mul (1/2)).const_sub (1/4)).fun_sub (J.fun_pow 2)).deriv
  rw [h]
  norm_num
  ring

theorem shape_work (d : MagneticData) (i : Axis) (z : SpaceTime) :
    (∑ j, ∑ k, q ((d.fields 1 2 1).P z) j k *
      spatialD (fun p => 2 * d.secondForm 1 2 1 p j k) z i) =
      -dx (fun p => d.energy 2 1 (p.2 0)) i z := by
  have C (r : ℝ) : spatialD (fun _ => r) z i = 0 := by simp [spatialD]
  have E (j k : Axis) :
      spatialD (fun p => 2 * d.secondForm 1 2 1 p j k) z i =
      2 * spatialD (fun p => d.secondForm 1 2 1 p j k) z i := by
    rw [spatialD_mul contDiff_const (shape_smooth d j k),C,zero_mul,zero_add]
  simp only [E,momentum_value,Fin.sum_univ_three]
  simp [MagneticData.secondForm,MagneticData.shapeMatrix,
    C,SpatialData.axis_deriv (d.smooth_longitudinal 1 2 1),
    SpatialData.axis_deriv (d.smooth_offDiag 1),dx,SpatialData.axis_deriv (energy_smooth d)]
  split_ifs
  · linear_combination factor d (z.2 0)
  · ring

theorem work_rate (d : MagneticData) (hf : RegularFields f) (eq : SliceEq f (d.fields 1 2 1))
    (hX : ∀ x : Spatial, ∀ i j : Axis, dt (fun z => q (f.X z) i j) (0,x) =
      2*d.secondForm 1 2 1 (0,x) i j) (i : Axis) (x : Spatial) :
    dt (work f i) (0,x) = -dx (fun z => d.energy 2 1 (z.2 0)) i (0,x) := by
  have E (j k) := (metric_smooth hf.P j k).mul (smooth_dx (metric_smooth hf.X j k) i)
  unfold work
  rw [dt_sum _ (fun j => ContDiff.sum (s:=univ) fun k _ => E j k),
    ← shape_work d i (0,x)]
  refine sum_congr rfl fun j _ => ?_
  rw [dt_sum _ (E j)]
  refine sum_congr rfl fun k _ => ?_
  have V (y : Spatial) : q (f.X (0,y)) = 1 := by
    rw [show f.X (0,y) = (d.fields 1 2 1).X (0,y) from congrArg (fun u => u.1.1) (eq y)]
    exact d.metric_value _ _ _ _
  have Z : dx (fun z => q (f.X z) j k) i (0,x) = 0 :=
    (spatial_trace (metric_smooth hf.X j k) (contDiff_const (c:=(1:Mat) j k))
      (fun y => by rw [V]) x i).trans (by simp [spatialD])
  have P : f.P (0,x) = (d.fields 1 2 1).P (0,x) := congrArg (fun u => u.1.2) (eq x)
  rw [dt_mul (metric_smooth hf.P j k) (smooth_dx (metric_smooth hf.X j k) i),Z,mul_zero,
    zero_add,P,dt_dx (metric_smooth hf.X j k)]
  exact congrArg (_ * ·) (spatial_trace (smooth_dt (metric_smooth hf.X j k))
    ((contDiff_const (c:=(2:ℝ))).mul (shape_smooth d j k)) (fun y => hX y j k) x i)

end RateM
open RateM

theorem gravM_rate (d : MagneticData) {f : Fields} (hf : RegularFields f)
    (eq : SliceEq f (d.fields 1 2 1)) (stress : Axis → Scalar)
    (hs : ∀ i, ContDiff ℝ ∞ (stress i))
    (hX : ∀ x : Spatial, ∀ i j : Axis, dt (fun z => q (f.X z) i j) (0,x) =
      2*d.secondForm 1 2 1 (0,x) i j)
    (hP : ∀ x : Spatial, ∀ i j : Axis, q (dt f.P (0,x)) i j +
      (∑ k, q ((d.fields 1 2 1).P (0,x)) i k * (2*d.secondForm 1 2 1 (0,x) k j)) =
        if i=j then stress i (0,x) else 0)
    (i : Axis) (x : Spatial) :
    dt (gravM f i) (0,x) =
      -dx (fun z => d.energy 2 1 (z.2 0)) i (0,x) - 2*dx (stress i) i (0,x) := by
  have H (y : Spatial) (a b : Axis) :
      dt (fun p => piMixed f p a b) (0,y) = if a=b then stress a (0,y) else 0 := by
    have X : f.X (0,y) = (d.fields 1 2 1).X (0,y) := congrArg (fun u => u.1.1) (eq y)
    have P : f.P (0,y) = (d.fields 1 2 1).P (0,y) := congrArg (fun u => u.1.2) (eq y)
    simp only [mixed_dt hf,hX,X,d.metric_value,Matrix.mul_one,P,hP]
  rw [split_gravM hf,dt_sub (work_smooth hf i) (contDiff_const.mul (divergence_smooth hf i)),
    work_rate d hf eq hX,dt_mul contDiff_const (divergence_smooth hf i),
    divergence_dt hf stress hs H,show dt (fun _ => (2:ℝ)) (0,x) = 0 by simp [dt],
    zero_mul,zero_add]

#print axioms M_eq_gravM
#print axioms gravM_rate
end EMKG.Full.Geometry.Charged.Jets.ADM
