import PhysicalStage
import GravityEquationImage

/-! The trial states are strong weighted coordinates. They may lie in
different bands while sharing the same cap on the whole lattice. -/
noncomputable section
namespace EMKG.Uniform.Torus
open Projection MeasureTheory Full Full.CoupledSymbol Series
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192
variable {α ι : Type} [Fintype α] {s : ℕ} {C A : ℝ} {δ : ι → ι → ℝ}
  {j : ι → Spatial → OJet}

open Physical (I q N)
open TimeRef
namespace Family
variable {κ e m L : ℝ} {b : Module.Basis α ℝ State} {n : ℕ}

def profile (s : ℕ) (z : SpaceN α n) : Freq → Fibre α :=
  unweight s (extend (mode n) (J (mode n) (taper n) z))

theorem profile_mode (s : ℕ) (z : SpaceN α n) (i : Band n) :
    profile s z (mode n i) = filtered s z i := by
  change (wt s (mode n i))⁻¹ • (extend (mode n) (J (mode n) (taper n) z) (mode n i)) = _
  rw [at_mode _ (mode_inj n)]
  rfl

theorem profile_sub (s : ℕ) (z y : SpaceN α n) :
    profile s (z-y) = profile s z - profile s y := by
  simp only [profile,map_sub]

theorem profile_bound (s : ℕ) (z : SpaceN α n) : Cap s (profile s z) ‖z‖ := by
  have cut : ‖J (mode n) (taper n) z‖ ≤ ‖z‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [Projection.cut,norm_smul,Real.norm_eq_abs,abs_of_nonneg (taper_range n _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (taper_range n _).2
  let v := extend (mode n) (J (mode n) (taper n) z)
  have bd : ‖v‖ ≤ ‖z‖ := (incl _ (mode_inj n) _).trans cut
  refine ⟨norm_nonneg _,fun Ω => ?_⟩
  have h := Projection.parseval s v
  refine le_trans ?_ (pow_le_pow_left₀ (norm_nonneg _) bd 2)
  rw [← h.tsum_eq]
  exact h.summable.sum_le_tsum Ω (fun _ _ => sq_nonneg _)

theorem filtered_size {z : SpaceN α n} (s : ℕ) (hz : ‖z‖ ≤ L) :
    Size s (mode n) (fun i => ‖filtered s z i‖) L := by
  simpa only [profile_mode] using band_size ((profile_bound s z).mono hz) n

def readState (b : Module.Basis α ℝ State) (a : Freq → Fibre α) (x : Spatial) : State :=
  ∑ i, (synth (fun d => a d i) x).re • b i

def trial (b : Module.Basis α ℝ State) (s : ℕ) (z : SpaceN α n) (x : Spatial) : OJet :=
  GravityEquation.rebuild (readState b (profile s z) x)

theorem trial_extract (b : Module.Basis α ℝ State) (s : ℕ) (z : SpaceN α n) (x : Spatial) :
    GravityEquation.extract (trial b s z x) = readState b (profile s z) x :=
  GravityEquation.extract_rebuild _

theorem finite_synthesis (b : Module.Basis α ℝ State) (s : ℕ) (z : SpaceN α n)
    (x : Spatial) :
    readState b (profile s z) x =
      ∑ i, (∑ k, phase x (mode n k) * filtered s z k i).re • b i := by
  apply Finset.sum_congr rfl
  intro i _
  have eq : synth (fun d => profile s z d i) x =
      ∑ k, phase x (mode n k) * filtered s z k i := by
    unfold synth
    rw [← (mode_inj n).tsum_eq,tsum_fintype]
    · simp only [profile_mode,smul_eq_mul]
    intro d hd
    by_contra hn
    have e : profile s z d = 0 := by
      change (wt s d)⁻¹ • (extend (mode n) (J (mode n) (taper n) z) d) = 0
      rw [away _ _ hn,smul_zero]
    apply hd
    simp [e]
  rw [eq]

#print axioms profile_bound
#print axioms filtered_size
#print axioms trial_extract
#print axioms finite_synthesis
end Family
end EMKG.Uniform.Torus
