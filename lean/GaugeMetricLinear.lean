import GaugeMetricPalatini

/-! Linearize the lowered Levi-Civita connection and raise its first
index only after taking the derivative. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open Set Filter Metric
open scoped Real Topology Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

open Finset
variable {X W : SpaceTime → V} {s v : Scalar} {f : Fields} {κ : ℝ}

private theorem lower_gamma (U : V) (Y : Axis → V) (hd : 0 < (q U).det) (a i j : Axis) :
    (∑ k, q U a k * gamma U Y k i j) =
      (q (Y i) j a + q (Y j) i a - q (Y a) i j) / 2 := by
  let L (c : Axis) := q (Y i) j c + q (Y j) i c - q (Y c) i j
  have E (k : Axis) : q U a k * gamma U Y k i j =
      (∑ c, q U a k * (q U)⁻¹ k c * L c) / 2 := by
    simp only [gamma,L,inv,mul_assoc,← mul_sum,mul_div_assoc]
  simp only [E,← sum_div]
  rw [sum_comm]
  simp only [← sum_mul,← Matrix.mul_apply,Matrix.mul_nonsing_inv _
    (isUnit_iff_ne_zero.mpr hd.ne')]
  simp [Matrix.one_apply,L]

theorem q_add_line (X Y : V) (r : ℝ) (i j : Axis) :
    q (X+r • Y) i j = q X i j + r * q Y i j := by simp [q,add_div,mul_div_assoc]

private theorem lower_slope (hX : ContDiff ℝ ∞ X) (hW : ContDiff ℝ ∞ W) (z : SpaceTime)
    (hd : 0 < (q (X z)).det) (a i j : Axis) :
    (∑ k, q (X z) a k * connectionSlope X W k i j z) =
    (q (spatialD W z i) j a + q (spatialD W z j) i a - q (spatialD W z a) i j) / 2 -
    ∑ k, q (W z) a k * spatialLeviCivita X k i j z := by
  let M (r : ℝ) := X z + r • W z
  let G (k : Axis) (r : ℝ) := spatialLeviCivita (X+r • W) k i j z
  have U : DifferentiableAt ℝ (fun r : ℝ => (r,z)) 0 :=
    differentiableAt_id.prodMk (differentiableAt_const z)
  have D (k) : HasDerivAt (G k) (connectionSlope X W k i j z) 0 :=
    (((metric_line_connection_smooth hX hW z hd k i j).differentiableAt (by simp)).comp
      (f:=fun r : ℝ => (r,z)) (0:ℝ) U).hasDerivAt
  have A (x y : ℝ) : HasDerivAt (fun r : ℝ => x+r*y) y 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const y).const_add x
  have Q (k) : HasDerivAt (fun r => q (M r) a k) (q (W z) a k) 0 := by
    simp only [M,q_add_line]
    exact A _ _
  have E := HasDerivAt.fun_sum (u:=univ) fun k _ => (Q k).fun_mul (D k)
  have T : ContDiff ℝ ∞ M := contDiff_const.add (contDiff_id.smul contDiff_const)
  have C : Continuous (fun r => (q (M r)).det) := continuous_iff_continuousAt.mpr fun _ =>
    (cd_det (M:=fun r => q (M r)) fun k l => cd_q T.contDiffAt k l).continuousAt
  have P : ∀ᶠ r in 𝓝 (0:ℝ), 0 < (q (M r)).det :=
    continuousAt_const.eventually_lt C.continuousAt (by simpa [M] using hd)
  let B (Y : Axis → V) := (q (Y i) j a + q (Y j) i a - q (Y a) i j) / 2
  have F := (A (B (spatialD X z)) (B (spatialD W z))).congr_of_eventuallyEq
    (f₁:=fun r => ∑ k, q (M r) a k * G k r) (by
      filter_upwards [P] with r hr
      have H : ContDiff ℝ ∞ (X + r • W) := hX.add (contDiff_const.smul hW)
      have Y (c) : spatialD (X+r • W) z c = spatialD X z c + r • spatialD W z c :=
        Shear.spatial_affine hX hW r z c
      change (∑ k, q ((X+r • W) z) a k * spatialLeviCivita (X+r • W) k i j z) = _
      have hd' : 0 < (q ((X+r • W) z)).det := hr
      simp only [spatialLeviCivita_eq_gamma _ H]
      rw [lower_gamma _ _ hd']
      simp only [B,Y,q_add_line]
      ring)
  have R := E.unique F
  simp only [G,M,zero_smul,add_zero,sum_add_distrib] at R
  exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans R)

theorem connectionSlope_eq (hX : ContDiff ℝ ∞ X) (hW : ContDiff ℝ ∞ W)
    (hd : ∀ z, 0 < (q (X z)).det) : connectionSlope X W = connLinear X W := by
  funext k i j z
  unfold connLinear
  simp only [← lower_slope hX hW z (hd z),mul_sum,← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul,inv,← Matrix.mul_apply,Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr (hd z).ne')]
  simp

#print axioms connectionSlope_eq
end EMKG.Full.Geometry.Charged.Jets.ADM
