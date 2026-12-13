import GalerkinDomain

/-! No coefficient, pairing, positivity constant, power estimate,
velocity representation or continuity premise on the time tube. -/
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

structure Reference (D W : Sets α) (b : Module.Basis α ℝ State) (s : ℕ) (κ e m : ℝ)
    (H r ρ A : ℝ) {n : ℕ} (y : ℕ → SpaceN α n) (steps : ℕ) (k : ℝ) : Prop where
  node : ∀ i ≤ steps, ∀ z, ‖z‖ ≤ 3*r → weaken α n (y i+z) ∈ W n
  strong : ∀ i < steps, ∀ z, ‖z‖ ≤ r → avg (y i) (y (i+1)) + z ∈ D n
  weak : ∀ i < steps, ∀ z, ‖z‖ ≤ r → ∀ v,
    ‖weaken α n (v-(avg (y i) (y (i+1))+z))‖ ≤ ρ → weaken α n v ∈ W n
  smooth : ∀ i < steps, Size (s+3) (mode n)
    (fun l => ‖filtered (s+2) (avg (y i) (y (i+1))) l‖) H
  defect : ∀ i < steps, ‖flow b κ e m (s+2) (avg (y i) (y (i+1))) -
    k⁻¹ • (y (i+1)-y i)‖ ≤ A*k^2

theorem uniform_tube {D W : Sets α} (d : Domain D b (s+2) C)
    (w : Domain W b (s+1) C) (kW : CompactRange W b (s+1))
    (hκ : κ ≠ 0) (hs : 4 ≤ s) (hc : 1 ≤ C) (mom : Moment C)
    (H r ρ : ℝ) (hr : 0 < r) (hρ : 0 < ρ) :
    ∃ c B P η : ℝ, 0 < c ∧ 0 ≤ B ∧ 0 ≤ P ∧ 0 < η ∧
    ∀ {n : ℕ}, 0 < (n:ℝ) → ∀ (y : ℕ → SpaceN α n) (steps : ℕ) (k A : ℝ),
      0 < k → k ≤ η → Reference D W b s κ e m H r ρ A y steps k →
      Tube (flow b κ e m (s+2)) (mass b κ e m (s+2)) (weaken α n)
        y steps k c B P A r := by
  obtain ⟨a,⟨p⟩⟩ := d.build κ e m
  obtain ⟨a',⟨q⟩⟩ := w.build κ e m
  have hc' := zero_le_one.trans hc
  obtain ⟨c,pc,forms⟩ := weak_forms q hκ mom hc' kW
  let L := max (limitCost (s+2) C a) (max d.B |H|)
  have big : limitCost (s+2) C a ≤ L := le_max_left _ _
  have bound : d.B ≤ L := le_max_of_le_right (le_max_left _ _)
  have hi : |H| ≤ L := le_max_of_le_right (le_max_right _ _)
  have hL := d.pos.trans bound
  let B := max (C*a') (speedCost (s+1) C L)
  have upper : C*a' ≤ B := le_max_left _ _
  have pos := (mul_nonneg hc' q.hA).trans upper
  have cost := cost_nonneg ((s+1)+1) hc' hL
  have pcost : 0 ≤ stageCost (s+1) C L := by unfold stageCost; positivity
  refine ⟨c,B,stageCost (s+1) C L,ρ/(B+1),pc,pos,pcost,by positivity,?_⟩
  intro n hn y steps k A hk small ref
  have sk : k*B ≤ ρ := by
    have hh := (le_div_iff₀ (by positivity : 0 < B+1)).mp small
    linarith only [hh,hk]
  refine ⟨fun i h z hz => (forms n _ (ref.node i h z hz)).1 z,?_,
    fun i h => continuous_ball p _ r (ref.strong i h),ref.defect⟩
  intro i h z hz
  let y₀ := avg (y i) (y (i+1))
  let v := y₀ + z
  have vv : v ∈ D n := ref.strong i h z hz
  have yy : y₀ ∈ D n := by simpa using ref.strong i h 0 (by simpa using hr.le)
  have smooth : Size (s+3) (mode n) (fun l => ‖filtered (s+2) y₀ l‖) L := by
    refine le_trans (ref.smooth i h) ?_
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg H) hi 2
  obtain ⟨power,speed⟩ := p.power hκ (Nat.le_succ_of_le hs) hc mom big hn (ix v vv) (ix y₀ yy)
    v y₀ rfl rfl (gap_le vv yy) ((d.bounded _ _ vv).trans bound) smooth
  have ve : v-y₀ = z := add_sub_cancel_left y₀ z
  rw [ve] at power
  have weak : weaken α n v ∈ W n := ref.weak i h z hz v (by
    change ‖weaken α n (v-v)‖ ≤ _
    simpa using hρ.le)
  obtain ⟨lower,ub,sym,motion⟩ := forms n v weak
  refine ⟨lower z,fun g => (ub z g).trans ?_,sym,power,speed.trans (le_max_right _ _),?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right upper (norm_nonneg _))
      (norm_nonneg _)
  · intro u hu g
    exact (motion u (ref.weak i h z hz u (hu.trans sk)) g).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right upper (norm_nonneg _)) (sq_nonneg _))

#print axioms uniform_tube
end Family
end EMKG.Uniform.Torus
