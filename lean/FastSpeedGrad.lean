import DirectLimit

/-! Compact control of the two oriented gradients. Reversing the
orientation negates the mesh and complementary gravitational slots.
No estimates of derivatives with respect to the full phase space occur. -/
noncomputable section
namespace EMKG.Full.Length
open Relative
open Repair.Midpoint.Gauge (Shifts turn step)
open Repair.JetVariation (Commuting)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

def orientJet (σ : Bool) (j : Jet) : ℝ × OJet :=
  if σ then (j.1,j.2.1,j.2.2.1,j.2.2.2.1)
  else (-j.1,(j.2.1.1,j.2.1.2.1,j.2.1.2.2.1,-j.2.1.2.2.2),j.2.2.1,j.2.2.2.2)

theorem orientJet_obs {G : Type} [Fintype G] (T : Shifts G) (h : ℝ) (σ : Bool)
    (x : Phase G) (i : G) :
    orientJet σ (slots (base h) (J T h) x i) = (step h σ,oObs T h σ i x) := by
  rw [slots_eq]
  cases σ with
  | true => rfl
  | false =>
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_)) <;> funext j <;>
      simp only [orientJet, oObs, observeG, LinearMap.coe_mk, AddHom.coe_mk,
        step, turn, Bool.false_eq_true, if_false, Equiv.symm_symm, mul_neg,
        inv_neg, Pi.neg_apply] <;> module

def siteGrad {G : Type} (T : Shifts G) (h κ e μ : ℝ) (σ : Bool) (x : Phase G) (i : G) :=
  oGrad κ e μ (step h σ) (oObs T h σ i x)

theorem compact_siteGrad (U : Region) (κ e μ : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {G : Type} [Fintype G] (T : Shifts G) (h : ℝ)
      (x : Phase G), Inside T h U x → ∀ σ i, ‖siteGrad T h κ e μ σ x i‖ ≤ B := by
  let f : ℝ × OJet → OJet := fun z => oGrad κ e μ z.1 z.2
  have continuous (σ : Bool) : ContinuousOn (f ∘ orientJet σ) U.S := by
    intro j hj
    have hc : Continuous (orientJet σ) := by
      cases σ <;> unfold orientJet <;> simp only [Bool.false_eq_true, if_false, if_true] <;> fun_prop
    have eq : (orientJet σ j).2.1.1 = j.2.1.1 := by cases σ <;> rfl
    have good := U.hs j hj
    have hg := oGrad_smooth κ e μ (orientJet σ j) (by rw [eq]; exact good.1)
      (by rw [eq]; exact good.2)
    exact (hg.continuousAt.comp hc.continuousAt).continuousWithinAt
  obtain ⟨A,hA⟩ := U.hc.exists_bound_of_continuousOn (continuous true)
  obtain ⟨B,hB⟩ := U.hc.exists_bound_of_continuousOn (continuous false)
  refine ⟨max 0 (max A B),le_max_left _ _,?_⟩
  intro G _ T h x hx σ i
  change ‖f (step h σ,oObs T h σ i x)‖ ≤ _
  rw [← orientJet_obs]
  apply le_max_of_le_right
  cases σ
  · exact le_max_of_le_right (hB _ (hx i))
  · exact le_max_of_le_left (hA _ (hx i))

def siteScatter {G : Type} (T : Shifts G) (h κ e μ : ℝ) (σ : Bool) (x : Phase G) :=
  scatter T h σ (siteGrad T h κ e μ σ x)

theorem canonical_scatter {G : Type} [Fintype G] (T : Shifts G) (h κ e μ : ℝ)
    (U : Region) (x a : Phase G) (hh : h ≠ 0) (he : e ≠ 0)
    (hx : Inside T h U x) (ha : Canonical (H T h κ e μ) omega x a) :
    a = (2 : ℝ)⁻¹ • (fromSites (siteScatter T h κ e μ true x) +
      fromSites (siteScatter T h κ e μ false x)) := by
  have good (i : G) : 0 < (Physical.q (x.1.1 i)).det ∧ 0 < Physical.N (x.1.1 i) := by
    have hg := U.hs _ (hx i)
    rw [slots_eq] at hg
    exact hg
  apply sub_eq_zero.mp
  apply omega_nondegenerate
  intro w
  have hv := (ha w).unique (oriented_variation T h κ e μ hh he x w
    (fun i => (good i).1) (fun i => (good i).2))
  have hs (σ : Bool) : orientedWork T h κ e μ σ x w =
      omega (fromSites (siteScatter T h κ e μ σ x)) w :=
    scatter_pair T h σ (siteGrad T h κ e μ σ x) w
  rw [sub_eq_add_neg,omega_add_left,← neg_one_smul ℝ,omega_smul_left,
    omega_smul_left,omega_add_left,hv,hs,hs]
  ring

#print axioms orientJet_obs
#print axioms compact_siteGrad
#print axioms canonical_scatter
end EMKG.Full.Length
