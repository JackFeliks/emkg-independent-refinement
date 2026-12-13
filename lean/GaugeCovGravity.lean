import GaugeCovKinetic

/-! The two gravitational terms have Lie weight one separately. No
gravitational or gauge constraint is imposed. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM.Cov
open Set Physical Finset
open scoped Matrix ContDiff
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576
variable {f : Fields} {m : Axis} {s : Scalar} {t : ℝ}

def kineticNum (f : Fields) : Scalar := fun z =>
  (mixed f z*mixed f z).trace - (mixed f z).trace * (mixed f z).trace/2

theorem num_s (hf : RegularFields f) : ContDiff ℝ ∞ (kineticNum f) :=
  (strace (smul_matrix (ms hf) (ms hf))).sub
    (((strace (ms hf)).mul (strace (ms hf))).div_const 2)

theorem md_scale {u : Scalar} (hu : ContDiff ℝ ∞ u) (c : ℝ) (m : Axis) (s : Scalar)
    (z : SpaceTime) : md m s (fun r => c*u r) z = c * md m s u z := by
  rw [mmul (contDiff_const (c:=c)) hu]
  simp [md,dt,dx,spatialD]

theorem num_rate (e : ℝ) (hf : RegularFields f) (hs : ContDiff ℝ ∞ s)
    (h : ∀ x : Spatial, timeField f (t,x) = lieVelocity e f m s (t,x)) (x : Spatial) :
    md m s (kineticNum f) (t,x) = 2*dx s m (t,x)*kineticNum f (t,x) := by
  have K := strace (ms hf)
  unfold kineticNum
  rw [msub (strace (smul_matrix (ms hf) (ms hf))) ((K.mul K).div_const 2),
    mhalf (K.mul K),mmul K K,mixed_square e hf hs h,mixed_trace e hf hs h]
  ring

def kin (κ : ℝ) (f : Fields) : Scalar := fun z => kinN κ (f.X z) (f.P z)

theorem kin_eq (κ : ℝ) (f : Fields) : kin κ f = fun z => κ / volume f z * kineticNum f z := by
  funext z
  simp only [kineticNum,← sq (mixed f z).trace]
  rfl

theorem kin_s (κ : ℝ) (hf : RegularFields f) : ContDiff ℝ ∞ (kin κ f) := by
  rw [kin_eq]
  exact (contDiff_const.div (volume_smooth hf)
    (fun z => (Real.sqrt_pos.mpr (hf.det z)).ne')).mul (num_s hf)

theorem kin_rate (κ e : ℝ) (hf : RegularFields f) (hs : ContDiff ℝ ∞ s)
    (h : ∀ x : Spatial, timeField f (t,x) = lieVelocity e f m s (t,x)) (x : Spatial) :
    md m s (kin κ f) (t,x) = dx s m (t,x)*kin κ f (t,x) := by
  have V (z) : volume f z ≠ 0 := (Real.sqrt_pos.mpr (hf.det z)).ne'
  have E : (fun z => volume f z * kin κ f z) = fun z => κ * kineticNum f z := by
    funext z
    rw [kin_eq]
    field_simp [V z]
  have Q := mmul (volume_smooth hf) (kin_s κ hf) m s (t,x)
  rw [E,md_scale (num_s hf) κ,num_rate e hf hs h,volume_rate hf (metric_from_lie e hf h) x] at Q
  apply mul_left_cancel₀ (V (t,x))
  have C : volume f (t,x)*kin κ f (t,x) = κ*kineticNum f (t,x) := congrFun E (t,x)
  linear_combination -Q - 2*dx s m (t,x)*C

end EMKG.Full.Geometry.Charged.Jets.ADM.Cov

namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical ConstraintContact Cov
open scoped ContDiff

def gravityDensity (κ : ℝ) (f : Fields) : Scalar :=
  fun z => kinN κ (f.X z) (f.P z) - vol (f.X z)*spatialScalar f.X z / κ

theorem gravity_lie {κ : ℝ} (hk : κ ≠ 0) (e : ℝ) {f : Fields} (hf : RegularFields f)
    {i : Axis} {s : Scalar} (S : Test s) {t : ℝ}
    (h : ∀ x : Spatial, timeField f (t,x) = lieVelocity e f i s (t,x)) (x : Spatial) :
    dt (gravityDensity κ f) (t,x) = dx (fun z => s z * gravityDensity κ f z) i (t,x) := by
  have U : ContDiff ℝ ∞ (spatialScalar f.X) :=
    contDiff_iff_contDiffAt.mpr fun _ => spatialScalar_reg (by simp) hf (field_smooth hf).contDiffAt
  have E : gravityDensity κ f = fun z =>
      kin κ f z - κ⁻¹*(volume f z * spatialScalar f.X z) := by
    funext z
    simp only [gravityDensity,kin,volume,div_eq_inv_mul]
  have V := (volume_smooth hf).mul U
  have A := (contDiff_const (c:=κ⁻¹)).mul V
  have G : ContDiff ℝ ∞ (gravityDensity κ f) := by rw [E]; exact (kin_s κ hf).sub A
  rw [product_dx S.left G]
  apply sub_eq_iff_eq_add.mp
  change md i s (gravityDensity κ f) (t,x) = _
  have P := metric_from_lie e hf h
  rw [E,msub (kin_s κ hf) A,md_scale V,mmul (volume_smooth hf) U,
    volume_rate hf P,Cov.scalar hf S.left P,kin_rate κ e hf S.left h]
  field_simp [hk]
  ring

#print axioms gravity_lie
end EMKG.Full.Geometry.Charged.Jets.ADM
