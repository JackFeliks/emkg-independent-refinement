import ConstraintEulerMatterFlux
import GowdyDensityCalculus

/-! Matter contribution to the longitudinal and transverse metric forces.
The test moves the full metric slot in the canonical density at fixed
physical lapse and shift. The densitized lapse is evaluated only at the
base point, so the derivative retains both subtraction terms. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Planar
open Physical ScalarVariation Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

def matterPart (e μ : ℝ) (X : V) (J : OJet) : ℝ :=
  let φ := J.2.1.1
  let p := J.2.1.2
  let E := J.2.2.1.2
  let B := J.2.2.2.2
  let w := fun i => chargedD e (J.2.2.1.1 i) φ (J.2.2.2.1.2 i)
  N X * (((∑ i, ∑ k, q X i k * E i * E k) + dot p p) / (2 * vol X) +
    vol X / 4 * (∑ i, ∑ j, ∑ k, ∑ l, inv X i k * inv X j l * B i j * B k l) +
    vol X / 2 * ((∑ i, ∑ j, inv X i j * dot (w i) (w j)) + μ ^ 2 * dot φ φ)) +
  ∑ i, shift X i * ((∑ j, E j * B i j) + dot p (w i))

theorem density_matterPart (κ e μ : ℝ) (J : OJet) :
    continuumDensity κ e μ J =
      kinetic κ J.1.1 J.1.2.1 + curvature κ J.1.1 J.1.2.2.1 +
      transport J.1.1 J.1.2.1 J.1.2.2.1 + driver κ J.1.1 J.1.2.1 J.1.2.2.1 +
      matterPart e μ J.1.1 J := rfl

namespace MatterSlice
open Gowdy
variable {f : Fields} {a R n b u d : SpaceTime → ℝ} (h : MatterSlice f a R n b u d)

private def metricVar (X H : V) (hd : 0 < (q X).det) (E μ : ℝ) (φ p y : Plane) :=
  let v := volumeVar X H hd
  let iv := inverseVar X H hd 0 0
  let rv := reciprocal v (by
    rw [show v.value = vol X from volumeVar_value _ _ _]
    exact (Real.sqrt_pos.mpr hd).ne')
  affineN X H *
    (((affineQ X H 0 0 * const (E^2) + const (dot p p)) * const (1/2)) * rv +
      (v * const (1/2)) * (iv * const (dot y y) + const (μ^2*dot φ φ))) +
    affineShift X H 0 * const (dot p y)

include h in
private theorem curve (e μ : ℝ) (z : SpaceTime) (H : V) :
    (fun r : ℝ => matterPart e μ (f.X z+r • H) (fieldJet f z)) =
    (metricVar (f.X z) H (h.regular.det z) (f.E 0 z) μ (f.φ z) (f.p z)
      (covX e (f.A 0) f.φ z)).curve := by
  have D (i : Axis) : chargedD e (f.A i z) (f.φ z) (spatialD f.φ z i) =
      if i=0 then covX e (f.A 0) f.φ z else 0 := by
    by_cases hi : i=0
    · subst i; exact (if_pos rfl).symm
    · simp [h.At i hi,h.transPhi z i hi,chargedD,hi]
  funext r
  simp only [matterPart,fieldJet,h.curl_zero,D,mul_zero,Finset.sum_const_zero,
    zero_add,add_zero,metricVar,curve_mul,curve_add,curve_const,affineQ_curve,affineN_curve,
    affineShift_curve,reciprocal,volumeVar_curve,inverseVar_curve]
  simp (config := {decide := true}) [Fin.sum_univ_three,h.Et 1 (by decide),h.Et 2 (by decide),dot]
  ring_nf
  simp

include h in
private theorem volume_slope (z : SpaceTime) (H : V) (s k : ℝ)
    (hq : q H = diag3 (2*a z*s) (R z*k) (R z*k)) :
    (volumeVar (f.X z) H (h.regular.det z)).slope = vol (f.X z)*(s+k) ∧
    (inverseVar (f.X z) H (h.regular.det z) 0 0).slope = -2*s/a z := by
  have A := h.metric.posA z
  have B := h.metric.posR z
  have X : q (f.X z) = Matrix.diagonal ![(Real.sqrt (a z))^2,R z,R z] := by
    rw [Real.sq_sqrt A.le]
    exact h.metric.metric z
  obtain ⟨V0,I0⟩ := volume_inverse_slope (f.X z) H (Real.sqrt (a z)) (R z)
    (Real.sqrt_pos.mpr A) B X (h.regular.det z)
  have f4 : Real.sqrt (a z)^4 = (a z)^2 := by rw [show 4=2*2 from rfl,pow_mul,Real.sq_sqrt A.le]
  rw [V0,I0,hq,f4,Real.sq_sqrt A.le,h.metric.volume]
  simp only [diag3,Matrix.diagonal_apply_eq]
  change Real.sqrt (a z)*R z/2*(2*a z*s/a z+(R z*k+R z*k)/R z) =
    Real.sqrt (a z)*R z*(s+k) ∧ -(2*a z*s)/(a z)^2 = -2*s/a z
  constructor <;> field_simp
  ring

private theorem metric_algebra (v a Q n E μ s k : ℝ) (φ p y : Plane)
    (hv : v ≠ 0) (ha : a ≠ 0) (hs : v^2 = a*Q) :
    n*v*(((2*a*s*E^2)*(1/2))*v⁻¹ +
      ((a*E^2+dot p p)*(1/2))*(-(v*(s+k))/v^2) +
      (v*(s+k)*(1/2)*(a⁻¹*dot y y+μ^2*dot φ φ) +
        v*(1/2)*((-2*s/a)*dot y y))) =
      n*((L a Q E μ φ-rho a Q E μ φ p y)*s+(W a Q μ φ y-rho a Q E μ φ p y)*k) := by
  calc
    _ = n*(a*s*E^2 - (a*E^2+dot p p)*(s+k)/2 +
        v^2*((s+k)*(a⁻¹*dot y y+μ^2*dot φ φ)-2*s/a*dot y y)/2) := by
      field_simp
      ring
    _ = _ := by
      rw [hs]
      unfold L W rho
      field_simp
      ring

include h in
theorem matter_force (e μ : ℝ) (z : SpaceTime) (H : V) (s k : ℝ)
    (hq : q H = diag3 (2*a z*s) (R z*k) (R z*k)) (hn : N H = 0) (hb : shift H = 0) :
    let y := covX e (f.A 0) f.φ z
    let r := rho (a z) (R z^2) (f.E 0 z) μ (f.φ z) (f.p z) y
    HasDerivAt (fun t : ℝ => matterPart e μ (f.X z+t • H) (fieldJet f z))
      (n z*((L (a z) (R z^2) (f.E 0 z) μ (f.φ z)-r)*s +
        (W (a z) (R z^2) μ (f.φ z) y-r)*k)) 0 := by
  intro y r
  obtain ⟨V0,I0⟩ := h.volume_slope z H s k hq
  have I : inv (f.X z) 0 0 = (a z)⁻¹ := by simp [inv,h.metric.inverse,diag3]
  have B : q (f.X z) 0 0 = a z := by simp [h.metric.metric,diag3]
  have K : q H 0 0 = 2*a z*s := by simp [hq,diag3]
  rw [h.curve]
  apply (ScalarVariation.tangent _).congr_deriv
  simp only [metricVar,affineN,affineQ,affineShift,reciprocal,slope_add,slope_mul,value_mul,
    value_add,value_affine,slope_affine,value_const,slope_const,volumeVar_value,inverseVar_value,
    h.lapse,hn,hb,I,B,K,V0,I0,Pi.zero_apply,mul_zero,zero_mul,zero_add,add_zero]
  exact metric_algebra (vol (f.X z)) (a z) (R z^2) (n z) (f.E 0 z) μ s k (f.φ z) (f.p z) y
    (h.metric.volume_pos z).ne' (h.metric.posA z).ne' (h.metric.volume_sq z)

#print axioms matter_force
end MatterSlice
end EMKG.Full.Geometry.Charged.Jets.Planar
