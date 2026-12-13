import TorusPickWalk

/-! Discrete displacement and local Taylor estimate on the universal cover. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Torus
open Set Filter
open scoped ContDiff Topology Real
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 24576
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Walk
variable {n : ℕ}

def lattice (n : ℕ) (x : Spatial) : Lift := fun i => ⌊x i / spacing n⌋
def site (n : ℕ) (a : Lift) : Grid n := fun i => a i

theorem site_step (n : ℕ) (m : Lift) (i : Axis) :
    site n (m + Pi.single i 1) = moves n i (site n m) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [site,moves,Repair.ProductWords.axis]
  · simp [site,moves,Repair.ProductWords.axis,Pi.single_eq_of_ne hj]

theorem step (u : Grid n → E) (i : Axis) (m : Lift) :
    u (site n (m + Pi.single i 1)) - u (site n m) = spacing n • delta n i u (site n m) := by
  rw [site_step,delta,smul_inv_smul₀ (spacing_pos n).ne']

theorem lattice_within (n : ℕ) (x y : Spatial) :
    Within (spacing n) (‖y-x‖ + spacing n) (lattice n x) (lattice n y) := by
  intro i
  have H := floorLift_delta n x y i
  have P := norm_le_pi_norm (y-x) i
  rw [Pi.sub_apply,Real.norm_eq_abs] at P
  rw [mul_sub]
  change |floorLift n y i - floorLift n x i| ≤ _
  exact abs_le.mpr ⟨by linarith [(abs_le.mp P).1,(abs_le.mp H).1],
    by linarith [(abs_le.mp P).2,(abs_le.mp H).2]⟩

theorem displacement {M R : ℝ} (hM : 0 ≤ M) (hR : 0 ≤ R) (u : Grid n → E)
    (D : ∀ i y, ‖delta n i u y‖ ≤ M) {a b : Lift} (B : Within (spacing n) R a b) :
    ‖u (site n b) - u (site n a)‖ ≤ 3 * M * R := by
  have h := spacing_pos n
  rw [mul_right_comm]
  apply telescope (fun m => u (site n m)) h hR hM B
  intro i m _
  rw [step,norm_smul,Real.norm_of_nonneg h.le]
  exact mul_le_mul_of_nonneg_left (D i _) h.le

def linearAt (n : ℕ) (p : Axis → E) (m : Lift) : E :=
  ∑ i, (spacing n * (m i : ℝ)) • p i

theorem linear_step (n : ℕ) (p : Axis → E) (m : Lift) (i : Axis) :
    linearAt n p (m + Pi.single i 1) - linearAt n p m = spacing n • p i := by
  simp only [linearAt,Pi.add_apply,Int.cast_add,mul_add,add_smul,Finset.sum_add_distrib,
    add_sub_cancel_left]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

theorem taylor {M R : ℝ} (hM : 0 ≤ M) (hR : 0 ≤ R) (u : Grid n → E)
    (DD : ∀ i j y, ‖delta n i (delta n j u) y‖ ≤ M) {a b : Lift}
    (B : Within (spacing n) R a b) :
    ‖u (site n b) - u (site n a) -
      ∑ i, (spacing n * (b i : ℝ) - spacing n * (a i : ℝ)) • delta n i u (site n a)‖ ≤
      9 * M * R ^ 2 := by
  let p (i : Axis) := delta n i u (site n a)
  let v (m : Lift) := u (site n m) - linearAt n p m
  have h := spacing_pos n
  have K (i : Axis) (m : Lift) (hm : Within (spacing n) R a m) :
      ‖v (m + Pi.single i 1) - v m‖ ≤ spacing n * (3 * M * R) := by
    unfold v
    rw [sub_sub_sub_comm,step,linear_step,← smul_sub,norm_smul,Real.norm_of_nonneg h.le]
    exact mul_le_mul_of_nonneg_left (displacement hM hR (delta n i u) (fun j => DD j i) hm) h.le
  have L := telescope v h hR (by positivity) B K
  unfold v at L
  rw [sub_sub_sub_comm,linearAt,linearAt,← Finset.sum_sub_distrib] at L
  simp only [← sub_smul] at L
  exact L.trans (le_of_eq (by ring))

#print axioms taylor
end Walk
end EMKG.Full.Geometry.Charged.Jets.Torus
