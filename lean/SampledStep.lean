import Uncapped
import SignedConsistency

/-! Sampling of a time-only midpoint step. All consistency tests concern
one spatial state. They make no assumption on accumulated time error. -/

noncomputable section
namespace EMKG.Full.PositiveStep
open Relative Repair.JetVariation
open Repair.Midpoint (mid)
open Repair.Midpoint.Gauge (Shifts)

set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {G : Type} [Fintype G]

/-- Local test at an auxiliary spatial state w. The canonical velocity b
is for the full discrete gravity and matter Hamiltonian at the sampled state. -/
def SpatialTest (T : Shifts G) (h κ e μ L P : ℝ)
    (S : E →ₗ[ℝ] Phase G) (F : E → E) (w : E) : Prop :=
  ∃ b : Phase G, Canonical (H T h κ e μ) omega (S w) b ∧
    ReferenceBounds T (2*h)⁻¹ (readout T h κ (fun _ => S w) 0) L ∧
    (∀ i, ‖J T h i (S (F w))‖ ≤ L) ∧ (∀ i, ‖J T h i (S (F w)-b)‖ ≤ P*h^2)

variable {T : Shifts G} {h κ e μ L P k : ℝ} {S : E →ₗ[ℝ] Phase G} {F : E → E}

/-- The secant of sampled data is exactly the sampled auxiliary velocity.
In particular there is no division by k, even when k is much smaller than h. -/
theorem sampled_step {x y : E}
    (step : y-x = k • F ((1/2:ℝ) • (x+y)))
    (test : SpatialTest T h κ e μ L P S F ((1/2:ℝ) • (x+y))) :
    Compare T h κ e μ L k (P^2*(Fintype.card G:ℝ)*(h^2)^2) (S x) (S y) := by
  let w := (1/2:ℝ) • (x+y)
  have eq : mid (S y) (S x) = S w := by
    unfold mid w
    rw [map_smul,map_add,add_comm (S y)]
  have sec : S y-S x = k • S (F w) := by rw [← map_sub,step,map_smul]
  obtain ⟨b,hb,ref,bnd,err⟩ := test
  refine ⟨S (F w),b,sec,by rw [eq]; exact hb,by rw [eq]; exact ref,bnd,?_⟩
  unfold defectSq mass
  calc
    _ ≤ ∑ _i : G, (P*h^2)^2 := Finset.sum_le_sum fun i _ =>
        pow_le_pow_left₀ (norm_nonneg _) (err i) 2
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      ring

/-- Signed lengths apply only to the stencil family. The physical observation
and its edge origins are held fixed. The two profiles describe the sampled
continuum velocity and the canonical lattice velocity. The discrepancy Q
allows a separate cutoff of the continuum equation. -/
def SignedSpatial (T : Shifts G) (h κ e μ L A B Q : ℝ)
    (S : E →ₗ[ℝ] Phase G) (F : E → E) (w : E) : Prop :=
  ∃ b : Phase G, Canonical (H T h κ e μ) omega (S w) b ∧
    ReferenceBounds T (2*h)⁻¹ (readout T h κ (fun _ => S w) 0) L ∧
    ∀ i, ∃ d v : ℝ → Jet,
      SignedSecond h A d ∧ SignedSecond h B v ∧ d 0 = v 0 ∧ ‖d 0‖ ≤ L ∧
      ‖J T h i (S (F w)) - (2:ℝ)⁻¹ • (d h + d (-h))‖ ≤ Q*h^2 ∧
      J T h i b = (2:ℝ)⁻¹ • (v h + v (-h))

theorem signed_spatial_test {w : E} {A B Q : ℝ}
    (hh : 0 ≤ h) (hh1 : h ≤ 1) (ha : 0 ≤ A) (hq : 0 ≤ Q)
    (data : SignedSpatial T h κ e μ L A B Q S F w) :
    SpatialTest T h κ e μ (L+A+Q) (A+B+Q) S F w := by
  obtain ⟨b,can,ref,prof⟩ := data
  have local_bound (i : G) : ‖J T h i (S (F w))‖ ≤ L+A+Q ∧
      ‖J T h i (S (F w)-b)‖ ≤ (A+B+Q)*h^2 := by
    obtain ⟨d,v,sd,sv,zero,base,cut,hb⟩ := prof i
    have ed := signed_average hh sd
    have ev := signed_average hh sv
    unfold signedError at ed ev
    rw [← zero,← hb] at ev
    have dist : ‖J T h i (S (F w))-d 0‖ ≤ (A+Q)*h^2 := by
      refine (norm_sub_le_norm_sub_add_norm_sub _ ((2:ℝ)⁻¹ • (d h + d (-h))) _).trans ?_
      exact (add_le_add cut ed).trans_eq (by ring)
    constructor
    · have h2 : h^2 ≤ 1 := by nlinarith only [hh,hh1]
      have bd := dist.trans (mul_le_of_le_one_right (add_nonneg ha hq) h2)
      exact (norm_le_norm_sub_add _ (d 0)).trans ((add_le_add bd base).trans_eq (by ring))
    · rw [map_sub]
      refine (norm_sub_le_norm_sub_add_norm_sub _ (d 0) _).trans ?_
      rw [norm_sub_rev (d 0)]
      exact (add_le_add dist ev).trans_eq (by ring)
  have le : L ≤ L+A+Q := by linarith
  refine ⟨b,can,?_,fun i => (local_bound i).1,fun i => (local_bound i).2⟩
  exact ⟨fun j i r => (ref.dw j i r).trans le,
    fun j i l r => (ref.dy j i l r).trans le,
    fun j i l r => (ref.dz j i l r).trans le,
    fun j i r => (ref.rz j i r).trans le⟩

#print axioms SpatialTest
#print axioms sampled_step
#print axioms SignedSpatial
#print axioms signed_spatial_test
end EMKG.Full.PositiveStep
