import BandProjection
import CoupledCore
import Taper

/-! Composition on the entire lattice. The S B coefficient is constructed
from the two spectra. Testing the operators on single modes suffices to
obtain the exact identities on every finite compression. -/
noncomputable section
namespace EMKG.Uniform.Projection
open Finset TimeRef
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 8192

variable {ι H : Type} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {s : ℕ} {C b : ℝ}

abbrev Kernel (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H] := Freq → H →L[ℝ] H

def Acts (M : Kernel H) (S : Ambient H →L[ℝ] Ambient H) : Prop :=
  ∀ (u : Ambient H) (n : Freq), HasSum (fun j => M (n-j) (u j)) ((S u) n)

def Columns (M : Kernel H) (S : Ambient H →L[ℝ] Ambient H) : Prop :=
  ∀ (p : Freq) (v : H) (n : Freq),
    S (lp.single (E:=fun _ : Freq => H) 2 p v) n = M (n-p) v

variable {M B : Kernel H} {S T : Ambient H →L[ℝ] Ambient H}

theorem Acts.columns (a : Acts M S) : Columns M S := by
  intro p v n
  let z : Ambient H := lp.single 2 p v
  have hh : HasSum (fun j => M (n-j) (z j)) (M (n-p) (z p)) :=
    hasSum_single p fun j hj => by
      rw [show z j = 0 from lp.single_apply_ne (E:=fun _ : Freq => H) 2 p v hj,map_zero]
  have h := (a z n).unique hh
  rwa [show z p = v from lp.single_apply_self (E:=fun _ : Freq => H) 2 p v] at h

theorem Columns.finite (a : Columns M S) (x : ι → Freq) (z : Modes ι H) (n : Freq) :
    S (extend x z) n = ∑ j, M (n-x j) (z j) := by
  rw [extend_eq,map_sum,lp.coeFn_sum,Finset.sum_apply]
  exact sum_congr rfl fun j _ => a _ _ _

variable [CompleteSpace H]

def compose (M B : Kernel H) : Kernel H := fun n => ∑' j, (M (n-j)).comp (B j)

theorem compose_sum (mom : Moment C) (hs : 4 ≤ s) (hb : 0 ≤ b)
    (am : ∀ Ω, Budget s Ω (fun n => ‖M n‖) b)
    (ab : ∀ Ω, Budget s Ω (fun n => ‖B n‖) b) (n : Freq) :
    HasSum (fun j => (M (n-j)).comp (B j)) (compose M B n) := by
  refine (product_summable mom hb hb hs hs M B (fun n j => (M (n-j)).comp (B j))
    am ab ?_ n).hasSum
  intro i j
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (norm_nonneg j)))
    (norm_nonneg _))

omit [CompleteSpace H] in
theorem compose_apply
    (h : ∀ n, HasSum (fun j => (M (n-j)).comp (B j)) (compose M B n)) (n : Freq) (v : H) :
    HasSum (fun j => M (n-j) (B j v)) (compose M B n v) :=
  (ContinuousLinearMap.apply ℝ H v).hasSum (h n)

omit [CompleteSpace H] in
theorem compose_columns (a : Acts M S) (t : Columns B T)
    (h : ∀ n, HasSum (fun j => (M (n-j)).comp (B j)) (compose M B n)) :
    Columns (compose M B) (S.comp T) := by
  intro p v n
  let z : Ambient H := lp.single 2 p v
  have base := (Equiv.addRight p).hasSum_iff.mpr (a (T z) n)
  refine HasSum.unique base ?_
  convert compose_apply h (n-p) v using 1
  funext j
  change M (n-(j+p)) (T z (j+p)) = _
  rw [show T z (j+p) = B (j+p-p) v from t _ _ _,add_sub_cancel_right,
    show n-(j+p) = n-p-j by abel]

omit [CompleteSpace H] in
theorem compose_linear (R : H →L[ℝ] H)
    (l : ∀ n v, R (M n v) = M n (R v)) (r : ∀ n v, R (B n v) = B n (R v))
    (h : ∀ n, HasSum (fun j => (M (n-j)).comp (B j)) (compose M B n))
    (n : Freq) (v : H) : R (compose M B n v) = compose M B n (R v) := by
  have a := R.hasSum (compose_apply h n v)
  simp only [l,r] at a
  exact a.unique (compose_apply h n (R v))

#print axioms Acts.columns
#print axioms Columns.finite
#print axioms compose_sum
#print axioms compose_apply
#print axioms compose_columns
#print axioms compose_linear
end EMKG.Uniform.Projection
