import RegScatterSite

/-! A two-neighborhood bound suffices for the raw and differentiated
observations of the scattered velocity. -/
noncomputable section
namespace EMKG.Full.Selector.Stencil
open Relative Length Speed
open Repair.Midpoint.Gauge (Shifts turn edge step rawCurl)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
variable {G : Type} {T : Shifts G} {x : G}
variable {h M : ℝ} {a : Phase G} {g : G → OJet}

theorem side (ha : Around T (Site T h a M) x) (hh : 0 < h) (hM : 0 ≤ M) (σ : Bool) :
    ‖MatterLift.signed T h σ x a.2‖ ≤ 6*M := by
  have hm : M ≤ 6*M := by linarith
  refine norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr ⟨?_,?_⟩,
    norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr ⟨?_,?_⟩,?_⟩⟩
  · apply (pi_norm_le_iff_of_nonempty _).mpr
    intro i
    cases σ
    · exact ((ha.2 false i).sites.2.1 i).trans hm
    · exact (ha.1.sites.2.1 i).trans hm
  · apply (pi_norm_le_iff_of_nonempty _).mpr
    intro i
    cases σ
    · exact ((ha.2 false i).sites.2.2.2.2.1 i).trans hm
    · exact (ha.1.sites.2.2.2.2.1 i).trans hm
  · exact (pi_norm_le_iff_of_nonempty _).mpr fun i => (ha.2 σ i).sites.2.2.1.trans hm
  · exact (pi_norm_le_iff_of_nonempty _).mpr fun i =>
      (signed σ hh (ha.1.scalar σ i)).trans hm
  · have one (p q : Axis) :
        ‖(edge T σ a.2.1.1 p (turn T σ q x) - edge T σ a.2.1.1 p x) / step h σ‖ ≤ 3*M := by
      rw [div_eq_inv_mul, ← smul_eq_mul]
      apply signed σ hh
      rw [mul_assoc]
      exact delta_link (u := a.2.1.1) (i := p) (ha.mono fun _ hy => hy.link p) σ σ q
    exact (pi_norm_le_iff_of_nonempty _).mpr fun i =>
      (pi_norm_le_iff_of_nonempty _).mpr fun j =>
        (norm_sub_le _ _).trans ((add_le_add (one j i) (one i j)).trans_eq (by ring))

theorem observed [Fintype G] (ha : Around T (Site T h a M) x)
    (hh : 0 < h) (hM : 0 ≤ M) : ‖J T h x a‖ ≤ 6*M := by
  have hm : M ≤ 6*M := by linarith
  have h0 : ‖(0:ℝ)‖ ≤ 6*M := by rw [norm_zero]; positivity
  have grav (i : Axis) := center hh (abs_of_pos hh) (ha.1.metric true i) (ha.1.metric false i)
  have p := ha.1.sites
  refine norm_prod_le_iff.mpr ⟨h0,norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr
    ⟨p.1.trans hm,norm_prod_le_iff.mpr ⟨p.2.2.2.1.trans hm,norm_prod_le_iff.mpr ⟨?_,?_⟩⟩⟩,
    norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr ⟨p.2.2.1.trans hm,p.2.2.2.2.2.trans hm⟩,
      norm_prod_le_iff.mpr ⟨side ha hh hM true, side ha hh hM false⟩⟩⟩⟩
  · exact (pi_norm_le_iff_of_nonempty _).mpr fun i => (grav i).1.trans hm
  · exact (pi_norm_le_iff_of_nonempty _).mpr fun i => (grav i).2.trans hm

theorem scatter_observed [Fintype G] (σ : Bool) (hh : 0 < h) (hM : 0 ≤ M)
    (hg : Around T (Around T (Good T h g M)) x) :
    ‖J T h x (fromSites (scatter T h σ g))‖ ≤ 6*(10*M) :=
  observed (hg.mono fun _ hy => scatter_site σ hh hM hy) hh (by positivity)

#print axioms scatter_observed
end EMKG.Full.Selector.Stencil
