import TrialFamily

/-! A change of weighted coordinates preserves the actual reconstructed
jet. Identical physical jets in different families have the same energy
form regardless of the Sobolev orders used for their estimates. -/
noncomputable section
namespace EMKG.Uniform.Torus
open Projection Full Full.CoupledSymbol Series TimeRef
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192
namespace Family
variable {α ι ι' : Type} [Fintype α] {s n : ℕ} {A A' κ e m : ℝ} {b : Module.Basis α ℝ State}
  {δ : ι → ι → ℝ} {j : ι → Spatial → OJet}
  {δ' : ι' → ι' → ℝ} {j' : ι' → Spatial → OJet}

theorem filtered_weaken (s : ℕ) (z : SpaceN α n) :
    filtered s (weaken α n z) = filtered (s+1) z := by
  funext i
  rw [filtered,filtered,Projection.cut,Projection.cut]
  change (wt s (mode n i))⁻¹ • (taper n (mode n i) • ((1+‖mode n i‖)⁻¹ • z i)) = _
  rw [smul_comm (taper n _),smul_smul,wt,wt,pow_succ,mul_inv]

theorem profile_weaken (s : ℕ) (z : SpaceN α n) :
    profile s (weaken α n z) = profile (s+1) z := by
  funext d
  by_cases hd : d ∈ Set.range (mode n)
  · obtain ⟨i,rfl⟩ := hd
    rw [profile_mode,profile_mode,filtered_weaken]
  have zero (r : ℕ) (y : SpaceN α n) : profile r y d = 0 := by
    change (wt r d)⁻¹ • (extend (mode n) (J (mode n) (taper n) y) d) = 0
    rw [away _ _ hd,smul_zero]
  rw [zero,zero]

theorem trial_weaken (b : Module.Basis α ℝ State) (s : ℕ) (z : SpaceN α n) :
    trial b s (weaken α n z) = trial b (s+1) z := by
  funext x
  rw [trial,trial,profile_weaken]

theorem weak_distance_le {Z : ι → SpaceN α n} (t u : ι) :
    distance (N₀:=fun _ => n) (fun v => weaken α n (Z v)) t u ≤ ‖weaken α n (Z t - Z u)‖ := by
  rw [map_sub]
  exact distance_le (Y:=fun v => weaken α n (Z v)) t u

theorem same_form (p : Family (s+2) δ j κ e m b A) (q : Family (s+1) δ' j' κ e m b A')
    (t : ι) (w : ι') (he : j t = j' w) (n : ℕ) :
    p.form t n = q.form w n := by
  have h := p.hm t
  rw [he] at h
  have eq := h.unique (q.hm w)
  rw [form,form,eq]

theorem same_field (p : Family (s+2) δ j κ e m b A) (q : Family (s+1) δ' j' κ e m b A')
    (t : ι) (w : ι') (he : j t = j' w) : p.field t = q.field w := by
  funext l
  have h := p.hf t l
  rw [he] at h
  exact h.unique (q.hf w l)

theorem same_force (p : Family (s+2) δ j κ e m b A) (q : Family (s+1) δ' j' κ e m b A')
    (t : ι) (w : ι') (he : j t = j' w) : p.force t = q.force w := by
  funext d
  ext1 i
  have left := sourceCoeff_eq (g:=fun x => b.coord i (GravityEquation.coupledSource κ e m (j t x)))
    p.chart.hs (component_cap (p.hr t) i) (p.src t i)
  have right := sourceCoeff_eq (g:=fun x => b.coord i (GravityEquation.coupledSource κ e m (j' w x)))
    q.chart.hs (component_cap (q.hr w) i) (q.src w i)
  rw [he] at left
  exact congrFun (left.symm.trans right) d

theorem same_velocity (p : Family (s+2) δ j κ e m b A) (q : Family (s+1) δ' j' κ e m b A')
    (t : ι) (w : ι') (he : j t = j' w) (z : SpaceN α n) :
    weaken α n (p.velocity t z) = q.velocity w (weaken α n z) := by
  rw [velocity,velocity,weak_rhs,filtered_weaken,same_field p q t w he,same_force p q t w he]

#print axioms same_field
#print axioms same_force
#print axioms same_velocity
#print axioms filtered_weaken
#print axioms profile_weaken
#print axioms trial_weaken
#print axioms weak_distance_le
#print axioms same_form

end Family

end EMKG.Uniform.Torus
