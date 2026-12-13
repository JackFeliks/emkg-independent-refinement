import RatePiVariation
import RateScalarVariation
import RateVectorVariation
import RateEndpoint

/-! Realization of three sectors of the smeared normal Hamiltonian.
The metric coefficient remains a parameter in the antisymmetric pairing. -/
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


variable {s : Scalar}

def realizedCoefficients (e μ : ℝ) (f : Fields) (A : SpaceTime → Mat) : Coeff :=
  ⟨A,normalScalarEuler e μ f,vectorCoeff e f⟩

theorem lift_matter (hk : κ ≠ 0) (e μ : ℝ) {g : ℝ → Fields}
    (h : ∀ r, RegularFields (g r)) (X : ∀ r, (g r).X = f.X)
    (P : ∀ r, (g r).P = f.P) (S : Test s) (t : ℝ)
    (C : ContDiff ℝ ∞ (fun y : ℝ × SpaceTime =>
      s y.2 * (volume f y.2 * normalMatterEnergy e μ (g y.1) y.2))) {L : ℝ}
    (D : HasDerivAt (fun r => spatialIntegral
      (fun z => s z * (volume f z * normalMatterEnergy e μ (g r) z)) t) L 0) :
    HasDerivAt (fun r => spatialIntegral (fun z => s z * H κ e μ (g r) z) t) L 0 := by
  let a (r : ℝ) (z : SpaceTime) := s z * (volume f z * normalMatterEnergy e μ (g r) z)
  let c (z : SpaceTime) := s z * H κ e μ (g 0) z - a 0 z
  have U (r : ℝ) : Continuous (a r) :=
    C.continuous.comp (continuous_const.prodMk continuous_id)
  have V : Continuous c := (S.left.continuous.mul (H_smooth κ e μ (h 0)).continuous).sub (U 0)
  have E (r : ℝ) : (fun z => s z * H κ e μ (g r) z) = fun z => c z + a r z := by
    funext z
    dsimp only [c,a,volume]
    rw [← normal_density κ e μ hk (h r),← normal_density κ e μ hk (h 0),X r,P r,X 0,P 0]
    ring
  have Q : (fun r => spatialIntegral (fun z => s z * H κ e μ (g r) z) t) =
      fun r => spatialIntegral c t + spatialIntegral (a r) t := by
    funext r
    rw [E,spatialIntegral_add V (U r)]
  rw [Q]
  exact D.const_add _

theorem H_scalar (hk : κ ≠ 0) (e μ : ℝ) (hf : RegularFields f) (hp : PeriodicFields f)
    (S : Test s) {u w : SpaceTime → Plane} (hu : ContDiff ℝ ∞ u) (pu : FieldPeriodic u)
    (hw : ContDiff ℝ ∞ w) (t : ℝ) :
    HasDerivAt (fun r => spatialIntegral (fun z => s z * H κ e μ (scalarCurve f u w r) z) t)
      (spatialIntegral (scalarPair e μ f s u w) t) 0 := by
  have R (r : ℝ) : RegularFields (scalarCurve f u w r) :=
    ⟨hf.X,hf.P,hf.A,hf.φ.add ((contDiff_const (c:=r)).smul hu),hf.E,
      hf.p.add ((contDiff_const (c:=r)).smul hw),hf.det,hf.lapse⟩
  exact lift_matter (f:=f) hk e μ R (fun _ => rfl) (fun _ => rfl) S t
    (scalar_action_smooth e μ hf S.left hu hw)
    (normal_scalar_variation e μ hf hp S hu pu hw t)

theorem H_vector (hk : κ ≠ 0) (e μ : ℝ) (hf : RegularFields f) (hp : PeriodicFields f)
    (S : Test s) {u w : Axis → Scalar} (hu : ∀ i, Test (u i))
    (hw : ∀ i, ContDiff ℝ ∞ (w i)) (t : ℝ) :
    HasDerivAt (fun r => spatialIntegral (fun z => s z * H κ e μ (vectorCurve f u w r) z) t)
      (spatialIntegral (vectorWork e f s u w) t) 0 := by
  have R (r : ℝ) : RegularFields (vectorCurve f u w r) :=
    ⟨hf.X,hf.P,fun i => (hf.A i).add ((contDiff_const (c:=r)).mul (hu i).left),hf.φ,
      fun i => (hf.E i).add ((contDiff_const (c:=r)).mul (hw i)),hf.p,hf.det,hf.lapse⟩
  exact lift_matter (f:=f) hk e μ R (fun _ => rfl) (fun _ => rfl) S t
    (vector_action_smooth e μ hf S hu hw) (vector_variation e μ hf hp S hu hw t)

theorem realized_pair (hk : κ ≠ 0) (e μ : ℝ) (hf : RegularFields f) (hp : PeriodicFields f)
    (A : SpaceTime → Mat) {v : Scalar} (S : Test s) (V : Test v) (r : ℝ) :
    spatialIntegral (normalPair κ e f (realizedCoefficients e μ f A) s v) r =
      spatialIntegral (normalCurrent κ e f s v) r :=
  pair_integral hk e hf hp _ S V r

#print axioms H_scalar
#print axioms H_vector
#print axioms realized_pair

end ADM

end EMKG.Full.Geometry.Charged.Jets
