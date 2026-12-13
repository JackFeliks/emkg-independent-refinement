import RegGradChart

/-! The two oriented gradients of the actual Hamiltonian satisfy the
same mixed difference bounds. The state increment z can be nonsymmetric.
No spatial regularity of z is assumed. -/
noncomputable section
namespace EMKG.Full.Selector
open Relative Length
open Repair.Midpoint.Gauge (Shifts step)
open scoped ContDiff
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

theorem gradient_rectangle (U : Region) (κ e μ C : ℝ) (hC : 0 ≤ C) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {I : Type} [Fintype I] (T : Shifts I) (h : ℝ) (p q z : Phase I),
      0 ≤ h → Inside T h U (p+z) → Inside T h U (q+z) → Inside T h U p →
      Inside T h U q → (∀ j, ‖J T h j (p-q)‖ ≤ C*h) →
      (∀ i j, ‖J T h (T i j) q - J T h j q‖ ≤ C*h) →
      (∀ i j, ‖J T h (T i j) (p-q) - J T h j (p-q)‖ ≤ C*h^2) → ∀ σ,
        let g := fun j => siteGrad T h κ e μ σ (p+z) j - siteGrad T h κ e μ σ (q+z) j -
          siteGrad T h κ e μ σ p j + siteGrad T h κ e μ σ q j
        (∀ j, ‖g j‖ ≤ L*h*‖J T h j z‖) ∧ ∀ i j,
          ‖g (T i j) - g j‖ ≤ L*h*(‖J T h (T i j) z - J T h j z‖ +
            h*(‖J T h (T i j) z‖ + ‖J T h j z‖)) := by
  let f : ℝ × OJet → OJet := fun z => oGrad κ e μ z.1 z.2
  have smooth (σ : Bool) (j : Jet) (hj : j ∈ U.S) :
      ContDiffAt ℝ ∞ (f ∘ orientJet σ) j := by
    have hc : ContDiff ℝ ∞ (orientJet σ) := by
      cases σ <;> unfold orientJet <;> simp only [Bool.false_eq_true, if_false, if_true] <;> fun_prop
    have eq : (orientJet σ j).2.1.1 = j.2.1.1 := by cases σ <;> rfl
    have good := U.hs j hj
    have hg := oGrad_smooth κ e μ (orientJet σ j) (by rw [eq]; exact good.1)
      (by rw [eq]; exact good.2)
    exact hg.comp j hc.contDiffAt
  obtain ⟨A,hA,ca⟩ := Rect.compact U.hc U.hv hC (smooth true)
  obtain ⟨B,_,cb⟩ := Rect.compact U.hc U.hv hC (smooth false)
  have both (σ : Bool) : Rect.Control U.S (f ∘ orientJet σ) C (max A B) := by
    cases σ
    · exact cb.mono (le_max_right _ _)
    · exact ca.mono (le_max_left _ _)
  refine ⟨max A B,hA.trans (le_max_left _ _),?_⟩
  intro I _ T h p q z hh hpz hqz hp hq hd heq hm σ g
  let s := slots (base h) (J T h)
  let d (j : I) := J T h j (p-q)
  let w (j : I) := J T h j z
  have add (x : Phase I) (j : I) : s x j + w j = s (x+z) j := by
    unfold s slots w
    rw [map_add,add_assoc]
  have sub (j : I) : s q j + d j = s p j := by
    unfold s slots d
    rw [map_sub,add_assoc,add_sub_cancel]
  have box (j : I) : Rect.Box U.S (s q j) (d j) (w j) :=
    ⟨hq j,by rw [sub]; exact hp j,by rw [add]; exact hqz j,by rw [sub,add]; exact hpz j⟩
  have site (x : Phase I) (j : I) :
      (f ∘ orientJet σ) (s x j) = siteGrad T h κ e μ σ x j := by
    rw [Function.comp_apply, show s x j = slots (base h) (J T h) x j by rfl,orientJet_obs]
    rfl
  have E (j : I) : g j = Rect.diff (f ∘ orientJet σ) (s q j) (d j) (w j) := by
    rw [Rect.diff,sub,add,add,site,site,site,site]
  constructor
  · intro j
    rw [E]
    exact (both σ).size (box j) hh (hd j)
  · intro i j
    rw [E,E]
    apply (both σ).move (box j) (box (T i j)) hh (hd _) (hd _) _ (hm i j)
    unfold s slots
    rw [add_sub_add_left_eq_sub]
    exact heq i j

#print axioms gradient_rectangle
end EMKG.Full.Selector
