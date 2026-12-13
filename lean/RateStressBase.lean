import RateForceBase
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Set Filter Physical Repair.Midpoint Repair.Midpoint.Gauge
open scoped ContDiff Topology Matrix
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

namespace ADM
open ConstraintContact
variable {κ e μ T : ℝ} {f : Fields}

open Gowdy


theorem flat_volume_line {X : V} (hx : q X = 1) (W : V) :
    HasDerivAt (fun r : ℝ => vol (X+r • W)) ((q W).trace / 2) 0 := by
  have hd : 0 < (q X).det := by simp [hx]
  have A : q X = Matrix.diagonal ![(1:ℝ)^2,1,1] := by
    rw [hx]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have D := (volume_inverse_slope X W 1 1 zero_lt_one zero_lt_one A hd).1
  apply (volumeVar X W hd).tangent.congr_deriv
  rw [D]
  simp [Matrix.trace,Fin.sum_univ_three]
  ring

theorem flat_inv_line {X : V} (hx : q X = 1) (W : V) (i j : Axis) :
    HasDerivAt (fun r : ℝ => inv (X+r • W) i j) (-q W i j) 0 := by
  have hd : 0 < (q X).det := by simp [hx]
  let J := inverseVar X W hd
  have H (k) : HasDerivAt (fun r : ℝ => q (X+r • W) k j) (q W k j) 0 := by
    simp_rw [← affineQ_curve]
    exact (affineQ X W k j).tangent
  have A : HasDerivAt (fun r : ℝ => ∑ k, inv (X+r • W) i k * q (X+r • W) k j)
      (∑ k, ((J i k).slope * q (X+(0:ℝ) • W) k j +
        inv (X+(0:ℝ) • W) i k * q W k j)) 0 := by
    apply HasDerivAt.fun_sum
    intro k _
    exact (J i k).tangent.fun_mul (H k)
  have C : Continuous (fun r : ℝ => (q (X+r • W)).det) := by
    apply Continuous.matrix_det
    apply continuous_matrix
    intro a b
    simp only [q,Matrix.of_apply]
    fun_prop
  have U : ∀ᶠ r : ℝ in 𝓝 0, (q (X+r • W)).det ≠ 0 :=
    (C.tendsto 0).eventually_ne (by simp [hx])
  have B : HasDerivAt (fun _ : ℝ => (1:Mat) i j) 0 0 := hasDerivAt_const _ _
  have E := A.unique (B.congr_of_eventuallyEq (by
    filter_upwards [U] with r hr
    exact congrFun (congrFun (Matrix.nonsing_inv_mul (q (X+r • W)) (isUnit_iff_ne_zero.mpr hr)) i) j))
  simp [inv,hx,Finset.sum_add_distrib,Matrix.one_apply] at E
  exact (J i j).tangent.congr_deriv (by linarith)

theorem flat_matter_expansion (d : MagneticData) (z : SpaceTime) (X : V) :
    let x := z.2 0
    flatMatter d z X =
      (q X 0 0 * d.B x ^ 2 + ((d.P x)^2 + (deriv d.B x/2)^2)) / (2 * vol X) +
      vol X / 2 * ((inv X 0 0 * inv X 1 1 - inv X 0 1 * inv X 1 0) * (deriv d.L x)^2) +
      vol X / 2 * (inv X 1 1 * (4 * d.L x^2) + 1) := by
  have D (i : Axis) : spatialD (d.fields 1 2 1).φ z i = 0 := by
    simp [MagneticData.fields,SpatialData.fields,spatialD]
  simp only [flatMatter,d.vector_deriv,D]
  simp (config := {decide := true}) [MagneticData.fields,SpatialData.fields,chargedD,dot,Fin.sum_univ_three]
  ring

end ADM

end EMKG.Full.Geometry.Charged.Jets
