import RegJoint
import RegPhysicalSlope

/-! The estimates are uniform over all accepted prefixes. The time supremum
runs over actual nodes, and the space supremum over all three directions. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Cauchy
open Set Filter PositiveStep Selector
open scoped ContDiff Topology Real
set_option maxHeartbeats 6900000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
open Physical ADM ADM.Bridge SmoothLimit ConstraintContact
open EMKG.Uniform EMKG.Uniform.Series EMKG.Uniform.Torus
open Repair.Midpoint (mid)
open Repair.ProductWords (axis)
variable {κ e μ T A F : ℝ} {b f : Fields}
open Algebra
variable {U : Region} {C L D : ℝ} {n N : ℕ} {seed : Seed}

def slopeError (T R P H : ℝ) (p : ℕ × ℕ) :=
  Real.sqrt (R^2*(2*π)^3) * Real.sqrt (spacing p.1) +
    jointError T P p + H*spacing p.1

theorem slopeError_zero (T R P H : ℝ) : Tendsto (slopeError T R P H) Refinement (𝓝 0) := by
  have hs : Tendsto (fun p : ℕ × ℕ => spacing p.1) Refinement (𝓝 0) :=
    spacing_limit.comp tendsto_fst
  unfold slopeError
  simpa only [Real.sqrt_zero,mul_zero,add_zero] using
    (((hs.sqrt.const_mul (Real.sqrt (R^2*(2*π)^3))).add (jointError_zero T P)).add (hs.const_mul H))

def SlopeLimit (κ e μ T : ℝ) (f : Fields) (seed : Seed) : Prop :=
  ∃ R P H : ℝ, 0 ≤ R ∧ 0 ≤ P ∧ 0 ≤ H ∧
  Tendsto (slopeError T R P H) Refinement (𝓝 0) ∧
  ∃ n₀ N₀ : ℕ, ∀ n ≥ n₀, ∀ N ≥ N₀, ∀ m ≤ N, ∀ x, Accepted κ e μ T n N seed m x →
    ∀ i ≤ m, EdgeRegular (moves n) (spacing n) (P+1) (x i) ∧
      SampleSlope n R P (T/N) (x i) (samplePhase f n (i*(T/N))) ∧
      ∀ a j, ‖jetSlope n (x i) a j - continuumSlope f (i*(T/N)) a (location n j)‖ ≤
        slopeError T R P H (n,N)

/-- The two initial rates are all that the slope argument needs. -/
theorem seed_slopes {s : ℕ} (ord : 4 ≤ s) (hk : κ ≠ 0) (he : e ≠ 0)
    (S : Spacetime κ e μ T b f) (near : Family.NearFlat s T f)
    (hA : 0 ≤ A) (hF : 0 ≤ F)
    (start : ∀ᶠ n in atTop, observedRms (moves n) (spacing n)
      (seed n - samplePhase f n 0) ≤ A * spacing n^2)
    (inc : ∀ᶠ n in atTop, ∀ i, observedRms (moves n) (spacing n)
      (Selector.translate (axis (n+1) i) (seed n - samplePhase f n 0) -
        (seed n - samplePhase f n 0)) ≤ F * spacing n ^ 3) :
    SlopeLimit κ e μ T f seed := by
  have law := (variational_iff κ e μ f S.regular S.periodic T).mp S.law
  obtain ⟨V,hpV,hqV,_,E⟩ :=
    reg_ref_solution_rate s κ e μ T hk he ord f S.regular S.periodic law near
      A hA
  obtain ⟨B,R,D,P,_,hR,_,hP,r,d,exist⟩ := regular_path_full hk he S.pos hF hpV hqV E
  obtain ⟨m,ready⟩ := eventually_atTop.1 (start.and inc)
  obtain ⟨H,hH,phys⟩ := physical_slope T f S.regular S.periodic
  refine ⟨R,P,H,hR,hP,hH,slopeError_zero _ _ _ _,max m r,max 1 d,?_⟩
  intro n hn N hN l hl y ac i hi
  obtain ⟨mn,rn⟩ := max_le_iff.mp hn
  obtain ⟨pN,dN⟩ := max_le_iff.mp hN
  obtain ⟨start,diff⟩ := ready n mn
  obtain ⟨x,v,run,edges,slopes,_⟩ := exist n rn N dN (seed n) diff start
  have eq := (run.prefix hl y).mp ac i hi
  rw [eq]
  have pos : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N from pN)
  have kt : 0 < T/N := div_pos S.pos pos
  have h : (i:ℝ)*(T/N) ∈ Icc 0 T := by
    refine ⟨mul_nonneg (Nat.cast_nonneg _) kt.le,?_⟩
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hi.trans hl)) kt.le).trans_eq
      (by field_simp)
  exact ⟨edges i (hi.trans hl),slopes i (hi.trans hl),phys h (slopes i (hi.trans hl))⟩

theorem Corrected.slopes {s : ℕ} (init : Corrected e b A seed)
    (ord : 4 ≤ s) (hk : κ ≠ 0) (he : e ≠ 0)
    (S : Spacetime κ e μ T b f) (near : Family.NearFlat s T f) :
    SlopeLimit κ e μ T f seed := by
  obtain ⟨F,hF,inc⟩ := init.edges S
  exact seed_slopes ord hk he S near (Real.sqrt_nonneg A) hF
    ((init.control S).mono fun _ h => h.2.2.2) inc

#print axioms seed_slopes
#print axioms slopeError_zero
#print axioms Corrected.slopes
end EMKG.Full.Geometry.Charged.Jets.Cauchy
