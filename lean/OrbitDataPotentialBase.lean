import BracketFit
noncomputable section
namespace EMKG.Full.Algebra
open Finset Filter Set Physical Relative Repair.Midpoint Repair.Midpoint.Gauge
open scoped RealInnerProductSpace ContDiff Topology Real
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 24576
variable {G : Type} [Fintype G] {T : Shifts G} {h : ℝ}
open Geometry Geometry.Charged Geometry.Charged.Jets Geometry.Charged.Jets.ADM
open Geometry.Gowdy
variable {κ e μ τ : ℝ} {f : Fields} {s : Scalar} {b : Axis → Scalar}
open PreQ Metric ConstraintContact
variable {C : ℝ} {u : ∀ n : ℕ, ℝ → Phase (Grid n)}


/-! Indefinite gauge potential in unnormalised grid conventions. The complementary
second difference is applied to the prescribed lapse and shift. -/

def rough (s : Scalar) (n : ℕ) (t : ℝ) (x : Grid n) (i : Axis) : ℝ :=
  Repair.Energy.R (moves n i) (2 * spacing n)⁻¹ (fun y => s (t,location n y)) x

def potential (κ : ℝ) (a : Smear) (n : ℕ) (t : ℝ) (y : Phase (Grid n)) : ℝ :=
  ∑ x, ∑ i, vol (y.1.1 x) * inv (y.1.1 x) i i / (2 * κ) / a.lapse (t,location n x) *
    ((rough a.lapse n t x i)^2 -
      ∑ j, ∑ k, q (y.1.1 x) j k * rough (a.shift j) n t x i * rough (a.shift k) n t x i)

/-- The quotient R/h extends smoothly through h = 0 by differencing
the extended signed quotient in the length variable. -/
def scaledR (s : Scalar) (i : Axis) (p : ProfilePoint) : ℝ :=
  signedQuotient (signedQuotient s (direction i)) ((1:ℝ),(0:SpaceTime))
    (2*p.2.1, -p.2.1, p.1, p.2.2)

theorem scaledR_smooth (S : Test s) (i : Axis) :
    ContDiff ℝ ∞ (scaledR s i) := by
  exact (signedQuotient_smooth (signedQuotient_smooth S.left (direction i))
    ((1:ℝ),(0:SpaceTime))).comp
    (show ContDiff ℝ ∞ (fun p : ProfilePoint => (2*p.2.1, -p.2.1, p.1, p.2.2)) by fun_prop)

theorem rough_eq (S : Test s) (n : ℕ) (t : ℝ) (x : Grid n) (i : Axis) :
    rough s n t x i = spacing n * scaledR s i (sampleAt n t x) := by
  have nh := (dh n).ne'
  have K : (-spacing n, t, location n x) + (2*spacing n) • ((1:ℝ),(0:SpaceTime)) =
      (spacing n, t, location n x) := by
    rw [Prod.smul_mk, smul_zero, smul_eq_mul, mul_one, Prod.mk_add_mk, add_zero]
    congr 1
    ring
  obtain ⟨p,m⟩ := signed_sites (S.periodic trivial) n t i x
  simp only [rough, Repair.Energy.R, scaledR, sampleAt]
  rw [signedQuotient_ne (signedQuotient_smooth S.left (direction i)) _ _ _ (by positivity),K,
    signedQuotient_ne S.left _ _ _ nh, signedQuotient_ne S.left _ _ _ (neg_ne_zero.mpr nh),p,m]
  simp only [smul_eq_mul]
  field_simp
  ring

#print axioms rough_eq

end EMKG.Full.Algebra
