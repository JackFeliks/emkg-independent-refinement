import ChargedBase
import GowdyDensityCalculus

/-! Working directly in the real canonical coordinates retains both components
of the charged scalar in the homogeneous variation. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Hamilton
open Physical ScalarVariation Gowdy Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

def sqPair (x : ℝ) (h : Plane) :=
  affine x h.1 * affine x h.1 + affine 0 h.2 * affine 0 h.2

def normVar (I : Axis → Axis → ScalarVariation) (x : ℝ) (b : Spatial) :=
  sum fun i => sum fun j => I i j * affine (along x i) (b i) * affine (along x j) (b j)

def material (X : V) (E p : ℝ) (U : CanonicalPoint) :=
  normVar (affineQ X U.1.1) E U.2.2.1 + sqPair p U.2.2.2

def potentialTerm (I : Axis → Axis → ScalarVariation) (e μ a f : ℝ) (U : CanonicalPoint) :=
  const (1/2)*(const (e^2)*normVar I a U.2.1.1+const (μ^2))*sqPair f U.2.1.2

def shiftTerm (X : V) (e a f p : ℝ) (U : CanonicalPoint) :=
  sum fun i => affineShift X U.1.1 i * (const e * affine (along a i) (U.2.1.1 i)) *
    (affine 0 U.2.2.2.2 * affine f U.2.1.2.1 - affine p U.2.2.2.1 * affine 0 U.2.1.2.2)

theorem material_values (m R E p : ℝ) (U : CanonicalPoint) :
    let M := material (Gowdy.config m R) E p U
    M.value=m^2*E^2+p^2 ∧
    M.slope=q U.1.1 0 0*E^2+2*m^2*E*U.2.2.1 0+2*p*U.2.2.2.1 := by
  simp [material,normVar,affineQ,sqPair,Fin.sum_univ_three,along,diag3]
  constructor <;> ring

theorem potential_values (m R e μ a f : ℝ) (hm : 0 < m) (hr : 0 < R) (U : CanonicalPoint)
    (I : Axis → Axis → ScalarVariation)
    (iv : ∀ i j,(I i j).value=inv (Gowdy.config m R) i j)
    (i0 : (I 0 0).slope= -q U.1.1 0 0/m^4) :
    let B := potentialTerm I e μ a f U
    B.value=(e^2*a^2/m^2+μ^2)*f^2/2 ∧
    B.slope= -(e^2*a^2*f^2*q U.1.1 0 0)/(2*m^4) + e^2*a*f^2*U.2.1.1 0/m^2 +
      (e^2*a^2/m^2+μ^2)*f*U.2.1.2.1 := by
  have ivd (i j : Axis) : (I i j).value=diag3 ((m^2)⁻¹) R⁻¹ R⁻¹ i j := by
    rw [iv,Physical.inv,inverse_config _ _ hm.ne' hr.ne']
  simp [potentialTerm,normVar,sqPair,Fin.sum_univ_three,along,ivd,diag3,i0]
  constructor <;> ring

theorem shift_slope (m R e a f p : ℝ) (U : CanonicalPoint) :
    (shiftTerm (Gowdy.config m R) e a f p U).slope = 0 := by
  simp [shiftTerm,affineShift]

theorem charged_square (e : ℝ) (X : V) (A : Spatial) (φ : Plane) :
    (∑ i,∑ j, inv X i j * dot (chargedD e (A i) φ 0) (chargedD e (A j) φ 0)) =
      e^2*(∑ i,∑ j,inv X i j * A i * A j)*dot φ φ := by
  simp only [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [chargedD,dot,Prod.fst_zero,Prod.snd_zero]
  ring

end EMKG.Full.Geometry.Charged.Hamilton
