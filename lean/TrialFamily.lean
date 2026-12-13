import TrialModes
import TorusReality
import PhysicalBounds

/-! No independent hypothesis on matter, momentum or gradient
spectra. Use one Hilbert-space distance even between different bands. -/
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

open GravityEquation (rebuild)
open Variation (VC Chart)
variable {N₀ : ι → ℕ} (Z : (t : ι) → SpaceN α (N₀ t))

def padded (z : SpaceN α n) := extend (mode n) (J (mode n) (taper n) z)

def distance (t u : ι) := ‖padded (Z t) - padded (Z u)‖

theorem padded_bound (z : SpaceN α n) : ‖padded z‖ ≤ ‖z‖ := by
  rw [padded,norm_extend _ (mode_inj n)]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [Projection.cut,norm_smul,Real.norm_eq_abs,abs_of_nonneg (taper_range n _).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (taper_range n _).2

theorem distance_le {Y : ι → SpaceN α n} (t u : ι) :
    distance (N₀:=fun _ => n) Y t u ≤ ‖Y t-Y u‖ := by
  simpa only [distance,padded,map_sub] using padded_bound (Y t - Y u)

theorem profile_change (s : ℕ) (t u : ι) :
    Cap s (profile s (Z t)-profile s (Z u)) (1*distance Z t u) := by
  rw [one_mul]
  let w := padded (Z t)-padded (Z u)
  have he : profile s (Z t)-profile s (Z u) = unweight s w :=
    (map_sub (unweight s) (padded (Z t)) (padded (Z u))).symm
  rw [he]
  refine ⟨norm_nonneg _,fun Ω => ?_⟩
  have g := Projection.parseval s w
  exact (g.summable.sum_le_tsum Ω (fun _ _ => sq_nonneg _)).trans_eq g.tsum_eq

theorem trial_control (b : Module.Basis α ℝ State) (hs : 4 ≤ s) (hL : 0 ≤ L)
    (hz : ∀ t, ‖Z t‖ ≤ L) : VC s (distance Z) (fun t => trial b s (Z t)) := by
  have h := real_control (a:=fun t => profile s (Z t)) hs hL zero_le_one
    (fun t => (profile_bound s (Z t)).mono (hz t)) (profile_change Z s)
  have g : VC s (distance Z) (fun t => readState b (profile s (Z t))) := by
    intro W
    simp only [readState,map_sum,map_smul,smul_eq_mul]
    exact .sum (fun i => (h i).mul (.const _) hs) hs
  exact g.map rebuild.toLinearMap

theorem jet_of_vector (v : VC s δ j) : JetFamily s δ j := by
  constructor
  · intro i
    exact v { toFun := fun z => z.1.1 i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  · intro i
    exact v { toFun := fun z => z.1.2.1 i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  · intro i k
    exact v { toFun := fun z => z.1.2.2.1 i k, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  · constructor
    · exact ⟨v { toFun := fun z => z.2.1.1.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl },
        v { toFun := fun z => z.2.1.1.2, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }⟩
    · exact ⟨v { toFun := fun z => z.2.1.2.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl },
        v { toFun := fun z => z.2.1.2.2, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }⟩
    · intro i
      exact v { toFun := fun z => z.2.2.1.1 i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    · intro i
      exact v { toFun := fun z => z.2.2.1.2 i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    · intro i
      exact ⟨v { toFun := fun z => z.2.2.2.1.2 i |>.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl },
        v { toFun := fun z => z.2.2.2.1.2 i |>.2, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }⟩
    · intro i k
      exact v { toFun := fun z => z.2.2.2.2 i k, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

theorem trial_family (b : Module.Basis α ℝ State) (κ e m : ℝ) (hL : 0 ≤ L)
    (hz : ∀ t, ‖Z t‖ ≤ L) {r D : ℝ}
    (g : GravityRaw s (distance Z) (fun t x => (trial b s (Z t) x).1.1) C r D) :
    ∃ B, Nonempty (Family s (distance Z) (fun t => trial b s (Z t)) κ e m b B) := by
  have h := jet_of_vector (trial_control Z b g.order hL hz)
  exact construct (from_raw g h.momentum h.gradient h.matter) (fun _ _ => norm_nonneg _) κ e m b

#print axioms distance_le
#print axioms profile_change
#print axioms trial_control
#print axioms jet_of_vector
#print axioms trial_family
end Family
end EMKG.Uniform.Torus
