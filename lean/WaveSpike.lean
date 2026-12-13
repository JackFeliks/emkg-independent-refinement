import WaveCommon
import WaveEdges

/-! A one-site lapse perturbation. Only the center and its six nearest
neighbors can see it in the full Hamiltonian jet. -/
noncomputable section
namespace EMKG.Full.Selector.Spike
open PositiveStep Relative Repair.JetVariation
open Repair.Midpoint (mid)
open Repair.Midpoint.Gauge (Shifts)
open scoped Real
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192
variable {n : ℕ} {a h : ℝ}

def bump (n : ℕ) (h a : ℝ) (x : Grid n) : V :=
  if x = 0 then EuclideanSpace.single 6 (a*h^2) else 0

def spike (n : ℕ) (h a : ℝ) : Phase (Grid n) :=
  ((bump n h a,0),0)

theorem bump_size (x : Grid n) (ha : 0 ≤ a) : ‖bump n h a x‖ ≤ a*h^2 := by
  by_cases hx : x = 0
  · simp [bump,hx,Real.norm_of_nonneg (show 0 ≤ a*h^2 by positivity)]
  · simpa [bump,hx] using (show 0 ≤ a*h^2 by positivity)

theorem jet_size (x : Grid n) (ha : 0 ≤ a) (hh : 0 < h) (hs : h ≤ 1) :
    ‖J (moves n) h x (spike n h a)‖ ≤ 2*a*h := by
  let T := moves n
  let b := bump n h a
  have bound (y : Grid n) : ‖b y‖ ≤ a*h^2 := bump_size y ha
  have nn : 0 ≤ 2*a*h := by positivity
  change ‖((0:ℝ), observeG T h x (b,0), MatterLift.extract T h x 0)‖ ≤ _
  rw [map_zero]
  simp only [observeG, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, norm_prod_le_iff,
    norm_zero, and_iff_right nn, and_iff_left nn]
  refine ⟨(bound x).trans ?_,(pi_norm_le_iff_of_nonneg nn).mpr ?_, (pi_norm_le_iff_of_nonneg nn).mpr ?_⟩
  · nlinarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ a*h by positivity),mul_nonneg ha hh.le]
  · intro i
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ (by positivity)]
    exact (norm_sub_le _ _).trans ((add_le_add (bound _) (bound _)).trans (by
      nlinarith only [show 0 ≤ a*h^2 by positivity]))
  · intro i
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ (by positivity)]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact (add_le_add ((norm_add_le _ _).trans (add_le_add (bound _) (bound _)))
      (mul_le_mul_of_nonneg_left (bound x) (by norm_num))).trans_eq (by ring)

def support (n : ℕ) : Finset (Grid n) :=
  insert 0 ((Finset.univ.image fun i => moves n i 0) ∪
    (Finset.univ.image fun i => (moves n i).symm 0))

theorem support_card (n : ℕ) : (support n).card ≤ 7 := by
  have l : (Finset.univ.image fun i => moves n i 0).card ≤ 3 := by
    simpa using (Finset.card_image_le (s:=Finset.univ) (f:=fun i => moves n i 0))
  have r : (Finset.univ.image fun i => (moves n i).symm 0).card ≤ 3 := by
    simpa using (Finset.card_image_le (s:=Finset.univ) (f:=fun i => (moves n i).symm 0))
  exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
    ((Finset.card_union_le _ _).trans (Nat.add_le_add l r)) 1)

theorem outside (x : Grid n) (hx : x ∉ support n) :
    J (moves n) h x (spike n h a) = 0 := by
  have h0 : x ≠ 0 := by intro e; exact hx (by simp [e,support])
  have hf (i : Axis) : moves n i x ≠ 0 := by
    intro e
    exact hx (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,(Equiv.symm_apply_eq _).mpr e.symm⟩)))
  have hb (i : Axis) : (moves n i).symm x ≠ 0 := by
    intro e
    exact hx (Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,(Equiv.apply_eq_iff_eq_symm_apply _).mpr e.symm⟩)))
  change ((0:ℝ), observeG (moves n) h x (bump n h a,0), MatterLift.extract (moves n) h x 0) = _
  simp [observeG,bump,h0,hf,hb]
  rfl

theorem rms (ha : 0 ≤ a) (hs : spacing n ≤ 1) (tiny : 28*a^2*spacing n ≤ (2*π)^3) :
    observedRms (moves n) (spacing n) (spike n (spacing n) a) ≤ (spacing n)^2 := by
  let h := spacing n
  have hh : 0 < h := Repair.ProductWords.step_pos (n+1)
  apply (observed_sq_iff _ _ _ (sq_nonneg _)).mpr
  rw [← Finset.sum_subset (Finset.subset_univ (support n)) (by
    intro x _ hx
    rw [outside x hx,norm_zero,zero_pow (by decide : 2 ≠ 0)])]
  have bd := Finset.sum_le_card_nsmul (support n)
    (fun x => ‖J (moves n) h x (spike n h a)‖^2) ((2*a*h)^2)
    (fun x _ => pow_le_pow_left₀ (norm_nonneg _) (jet_size x ha hh hs) 2)
  rw [nsmul_eq_mul] at bd
  refine bd.trans ((mul_le_mul_of_nonneg_right
    (show ((support n).card:ℝ) ≤ 7 by exact_mod_cast support_card n) (sq_nonneg _)).trans ?_)
  apply le_of_mul_le_mul_left _ hh
  have hv : (Fintype.card (Grid n):ℝ)*h^3 = (2*π)^3 := grid_volume n
  calc
    _ = h^2*(28*a^2*h) := by ring
    _ ≤ h^2*(2*π)^3 := mul_le_mul_of_nonneg_left tiny (sq_nonneg _)
    _ = h*((h^2)^2*(Fintype.card (Grid n):ℝ)) := by rw [← hv]; ring

#print axioms rms

#print axioms jet_size
#print axioms outside
end EMKG.Full.Selector.Spike
