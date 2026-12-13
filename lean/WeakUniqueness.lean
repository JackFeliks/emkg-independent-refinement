import SubspacePhysical

/-! Compare two actual midpoint roots one derivative lower. At that order
both trial stages have the extra derivative needed on the reference side. -/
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
open scoped ContDiff
open TimeRef
namespace Family
variable {κ e m L : ℝ} {b : Module.Basis α ℝ State} {n : ℕ}

theorem weaken_flow (b : Module.Basis α ℝ State) (κ e m : ℝ) (s : ℕ) (z : SpaceN α n) :
    weaken α n (flow b κ e m (s+1) z) = flow b κ e m s (weaken α n z) := by
  simp only [flow,filtered_weaken,trial_weaken,weak_rhs]

theorem weaken_injective (α : Type) [Fintype α] (n : ℕ) :
    Function.Injective (weaken α n) := by
  intro u v h
  ext1 i
  have eq := congrArg (fun z : SpaceN α n => z i) h
  change (1+‖mode n i‖)⁻¹ • u i = (1+‖mode n i‖)⁻¹ • v i at eq
  exact smul_right_injective _ (by positivity : (1+‖mode n i‖)⁻¹ ≠ 0) eq

theorem zero_of_power {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Form E) (v f : E) {c P k : ℝ} (hc : 0 < c) (hP : 0 ≤ P)
    (hk : 0 < k) (sk : k ≤ c/(P+1)) (low : c*‖v‖^2 ≤ M v v)
    (power : M v f ≤ P*‖v‖^2) (eq : v = (k/2) • f) : v = 0 := by
  have le : k/2*P < c := by
    have := (le_div_iff₀ (by positivity : 0 < P+1)).mp sk
    linarith
  have iden : M v v = (k/2) * M v f := by
    exact (congrArg (M v) eq).trans (map_smul (M v) (k/2) f)
  by_contra hv
  have small := mul_lt_mul_of_pos_right le (pow_pos (norm_pos_iff.mpr hv) 2)
  have bd := low.trans (iden.le.trans (mul_le_mul_of_nonneg_left power (by positivity)))
  rw [← mul_assoc] at bd
  exact (not_lt_of_ge bd) small

theorem uniform_unique {D W : Sets α} (d : Domain D b (s+2) C)
    (w : Domain W b (s+1) C) (kW : CompactRange W b (s+1))
    (hκ : κ ≠ 0) (hs : 4 ≤ s) (hc : 1 ≤ C) (mom : Moment C) :
    ∃ η : ℝ, 0 < η ∧ ∀ {n : ℕ}, 0 < (n:ℝ) → ∀ (k : ℝ), 0 < k → k ≤ η →
      ∀ (u v : SpaceN α n), weaken α n u ∈ W n → weaken α n v ∈ W n → v ∈ D n →
      u-v = (k/2) • (flow b κ e m (s+2) u - flow b κ e m (s+2) v) → u = v := by
  obtain ⟨a,⟨p⟩⟩ := w.build κ e m
  have hC := zero_le_one.trans hc
  obtain ⟨c,pc,forms⟩ := weak_forms p hκ mom hC kW
  let L := max (limitCost (s+1) C a) (max w.B d.B)
  have big : limitCost (s+1) C a ≤ L := le_max_left _ _
  have bound : w.B ≤ L := le_max_of_le_right (le_max_left _ _)
  have ref : d.B ≤ L := le_max_of_le_right (le_max_right _ _)
  have hL := d.pos.trans ref
  have cost := cost_nonneg (s+1) hC hL
  have hP : 0 ≤ stageCost s C L := by unfold stageCost; positivity
  refine ⟨c/(stageCost s C L + 1),by positivity,?_⟩
  intro n hn k hk sk u v hu hv hd eq
  have smooth : Size (s+2) (mode n) (fun i => ‖filtered (s+1) (weaken α n v) i‖) L := by
    rw [filtered_weaken]
    exact filtered_size _ ((d.bounded _ _ hd).trans ref)
  have power := (p.power hκ hs hc mom big hn (ix _ hu) (ix _ hv) _ _ rfl rfl
    (gap_le hu hv) ((w.bounded _ _ hu).trans bound) smooth).1
  have iden := congrArg (weaken α n) eq
  rw [map_sub,map_smul,map_sub,weaken_flow,weaken_flow] at iden
  have low := (forms n u hu).1 (weaken α n u - weaken α n v)
  dsimp only at low
  rw [← lower_mass b κ e m (s+1) u] at low
  exact weaken_injective α n (sub_eq_zero.mp
    (zero_of_power _ _ _ pc hP hk sk low power iden))

#print axioms weaken_flow
#print axioms weaken_injective
#print axioms zero_of_power
#print axioms uniform_unique
end Family
end EMKG.Uniform.Torus
