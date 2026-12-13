import NearFlatLimit

/-! A spatial Lipschitz bound at each fixed time and mesh width controls all
centered and remainder observations of the sampled physical fields. -/
noncomputable section
namespace EMKG.Full.PositiveStep
open Set Relative Repair.JetVariation
open Repair.Midpoint.Gauge (Shifts)
open Repair.Energy (D R)

set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 90000

private theorem stencil_of_edges {G : Type} (T : Equiv.Perm G) (f : G → ℝ)
    {h L : ℝ} (hh : 0 < h) (ha : ∀ x, |f (T x) - f x| ≤ L * h) (x : G) :
    |D T (2*h)⁻¹ f x| ≤ L ∧ |R T (2*h)⁻¹ f x| ≤ L := by
  have hp := abs_le.mp (ha x)
  have hm := abs_le.mp (ha (T.symm x))
  rw [T.apply_symm_apply] at hm
  have hh' : 0 < 2 * h := by positivity
  unfold D R
  rw [abs_mul, abs_of_pos (inv_pos.mpr hh'), inv_mul_le_iff₀ hh', abs_mul,
    abs_of_pos (inv_pos.mpr hh'), inv_mul_le_iff₀ hh']
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith only [hp.1, hp.2, hm.1, hm.2]

abbrev Reading := V × (I → V) × (I → V)

def reading (κ : ℝ) (j : Jet) : Reading := (reducedJet κ j, j.2.1.2.2)

private theorem component_bounds {G : Type} (T : Shifts G) (A : G → Reading)
    {h L : ℝ} (hh : 0 < h) (ha : ∀ i x, ‖A (T i x) - A x‖ ≤ L * h) :
    ReferenceBounds T (2*h)⁻¹ (fun k =>
      ⟨fun x => (A x).1 k, fun j x => (A x).2.1 j k, fun j x => (A x).2.2 j k⟩) L := by
  have hw (k : Fin 10) (i : I) (x : G) : |(A (T i x)).1 k - (A x).1 k| ≤ L * h := by
    let d := A (T i x) - A x
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le d.1 k).trans ((norm_fst_le d).trans (ha i x))
  have hy (k : Fin 10) (i j : I) (x : G) :
      |(A (T i x)).2.1 j k - (A x).2.1 j k| ≤ L * h := by
    let d := A (T i x) - A x
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (d.2.1 j) k).trans ((norm_le_pi_norm d.2.1 j).trans
      ((norm_fst_le d.2).trans ((norm_snd_le d).trans (ha i x))))
  have hz (k : Fin 10) (i j : I) (x : G) :
      |(A (T i x)).2.2 j k - (A x).2.2 j k| ≤ L * h := by
    let d := A (T i x) - A x
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (d.2.2 j) k).trans ((norm_le_pi_norm d.2.2 j).trans
      ((norm_snd_le d.2).trans ((norm_snd_le d).trans (ha i x))))
  exact ⟨fun k i x => (stencil_of_edges (T i) (fun b => (A b).1 k) hh (hw k i) x).1,
    fun k i j x => (stencil_of_edges (T i) (fun b => (A b).2.1 j k) hh (hy k i j) x).1,
    fun k i j x => (stencil_of_edges (T i) (fun b => (A b).2.2 j k) hh (hz k i j) x).1,
    fun k i x => (stencil_of_edges (T i) (fun b => (A b).2.2 i k) hh (hz k i i) x).2⟩

/-- The spatial Lipschitz constant is common to the specified times and widths. -/
def ReadingBound (κ t L : ℝ) (f : Fields) : Prop :=
  ∀ t₀ ∈ Icc 0 t, ∀ h ∈ Icc (0 : ℝ) 1, ∀ x ∈ cube, ∀ y ∈ cube,
    ‖reading κ (fullProfile f (t₀,h,x)) - reading κ (fullProfile f (t₀,h,y))‖ ≤ L * ‖x - y‖

/-- At the periodic seam use the forward lift of the neighbouring site. -/
theorem direct_read (κ t L : ℝ) (hL : 0 ≤ L) (f : Fields) (hf : RegularFields f)
    (pf : PeriodicFields f) (bound : ReadingBound κ t L f)
    (n : ℕ) (t₀ : ℝ) (hh : spacing n ≤ 1) (ht : t₀ ∈ Icc 0 t) :
    ReferenceBounds (moves n) (2*spacing n)⁻¹
      (readout (moves n) (spacing n) κ (fun _ => samplePhase f n t₀) 0) L := by
  let T := moves n
  let h := spacing n
  let v := samplePhase f n t₀
  let A (x : Grid n) := reading κ (h, observeG T h x v.1, MatterLift.extract T h x v.2)
  have he (x : Grid n) : A x = reading κ (fullProfile f (sampleAt n t₀ x)) := by
    rw [← fullProfile_sample f hf pf n t₀ x, slots_eq]
  have ph : 0 < h := Repair.ProductWords.step_pos (n+1)
  have edge (i : I) (x : Grid n) : ‖A (T i x) - A x‖ ≤ L*h := by
    have seam := fullProfile_periodic f hf pf t₀ h _ _ (forward_location_periodic n i x)
    change fullProfile f (t₀,h,forwardLocation n i x) = fullProfile f (sampleAt n t₀ (T i x)) at seam
    rw [he, he, ← seam]
    exact (bound t₀ ht h ⟨ph.le,hh⟩ _ (lift_box n i x) _ (location_box n x)).trans
      (mul_le_mul_of_nonneg_left (forward_location_dist n i x) hL)
  exact component_bounds T A ph edge

#print axioms ReadingBound
#print axioms direct_read

/-- The compact physical region determines a Lipschitz factor for the wave
readout using only spatial increments of the gravitational jet. -/
theorem region_read (κ : ℝ) (U : Region) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (n : ℕ) (u : Phase (Grid n)) (B : ℝ),
      Inside (moves n) (spacing n) U u →
      (∀ i x, ‖observeG (moves n) (spacing n) (moves n i x) u.1 -
        observeG (moves n) (spacing n) x u.1‖ ≤ B * spacing n) →
      ReferenceBounds (moves n) (2*spacing n)⁻¹
        (readout (moves n) (spacing n) κ (fun _ => u) 0) (L*B) := by
  let S : Set Physical.GJet := (fun j : Jet => j.2.1) '' U.S
  let lift (g : Physical.GJet) : Jet := (0,g,0)
  let r (g : Physical.GJet) := reading κ (lift g)
  have hc : IsCompact S := U.hc.image (by fun_prop : Continuous (fun j : Jet => j.2.1))
  have hv : Convex ℝ S := by
    rintro _ ⟨j,hj,rfl⟩ _ ⟨k,hk,rfl⟩ a b ha hb he
    exact ⟨_,U.hv hj hk ha hb he,rfl⟩
  have hr : ContDiffOn ℝ 1 r S := by
    rintro _ ⟨j,hj,rfl⟩
    have hd : Domain (lift j.2.1) := U.hs j hj
    have hl : ContDiffAt ℝ 1 lift j.2.1 := by dsimp [lift]; fun_prop
    exact (((reducedJet_order 1 κ _ hd).comp _ hl).prodMk hl.snd.fst.snd.snd).contDiffWithinAt
  obtain ⟨L,hL⟩ := hr.exists_lipschitzOnWith one_ne_zero hv hc
  refine ⟨L,L.coe_nonneg,?_⟩
  intro n u B hu bound
  let g (x : Grid n) := observeG (moves n) (spacing n) x u.1
  have mem (x : Grid n) : g x ∈ S := by
    exact ⟨_,hu x,congrArg (fun j : Jet => j.2.1) (slots_eq (moves n) (spacing n) u x)⟩
  have edge (i : I) (x : Grid n) : ‖r (g (moves n i x)) - r (g x)‖ ≤ (L:ℝ)*B*spacing n :=
    (hL.norm_sub_le (mem _) (mem _)).trans
      ((mul_le_mul_of_nonneg_left (bound i x) L.coe_nonneg).trans_eq (mul_assoc _ _ _).symm)
  exact component_bounds (moves n) (fun x => r (g x)) (Repair.ProductWords.step_pos (n+1)) edge

#print axioms region_read
end EMKG.Full.PositiveStep
