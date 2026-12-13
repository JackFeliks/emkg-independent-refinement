import PathScale
import EdgeStep

/-! Convex restrictions on the genuine midpoints of a history. No reference
trajectory occurs in this set, so the step length can change. -/
noncomputable section
namespace EMKG.Full.Selector
open Set Filter PositiveStep Relative Repair.JetVariation
open Repair.Midpoint (mid)
open Repair.ProductWords (axis)
open scoped ContDiff Topology Real
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
variable {κ e μ T k h C L P B : ℝ} {U : Region} {n N : ℕ}

def pathEdge (u : Phase (Grid n)) (i : Fin N) (a : Fin 3) (j : Grid n)
    (p : History n N) : Jet :=
  let w := mid (traceAt u p (i.val+1)) (traceAt u p i.val)
  J (moves n) (spacing n) (moves n a j) w - J (moves n) (spacing n) j w

def capBody (U : Region) (N : ℕ) (u : Phase (Grid n)) (C : ℝ) : Set (History n N) :=
  pathBody U N u ∩ {p | ∀ i : Fin N, ∀ a j, ‖pathEdge u i a j p‖ ≤ C * spacing n}

variable {u : Phase (Grid n)} {p : History n N}

theorem pathEdge_cont (u : Phase (Grid n)) (i : Fin N) (a : Fin 3) (j : Grid n) :
    Continuous (pathEdge u i a j) := by
  unfold pathEdge traceAt mid
  fun_prop

theorem cap_compact (U : Region) (N : ℕ) (u : Phase (Grid n)) (C : ℝ) :
    IsCompact (capBody U N u C) := by
  apply (path_compact U N u).inter_right
  simp only [Set.setOf_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun a => isClosed_iInter fun j =>
    isClosed_le (pathEdge_cont u i a j).norm continuous_const

theorem cap_convex (U : Region) (N : ℕ) (u : Phase (Grid n)) (C : ℝ) :
    Convex ℝ (capBody U N u C) := by
  apply (path_convex U N u).inter
  intro p hp q hq r s hr hs hrs i a j
  have eq : pathEdge u i a j (r • p + s • q) =
      r • pathEdge u i a j p + s • pathEdge u i a j q := by
    have mix (l : ℕ) : traceAt u (r • p + s • q) l =
        r • traceAt u p l + s • traceAt u q l := by
      simp only [traceAt, Pi.add_apply, Pi.smul_apply, show r = 1-s by linarith]
      module
    unfold pathEdge
    simp only [mix,mid,map_smul,map_add]
    module
  rw [eq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hr,Real.norm_of_nonneg hs]
  refine (add_le_add (mul_le_mul_of_nonneg_left (hp i a j) hr)
    (mul_le_mul_of_nonneg_left (hq i a j) hs)).trans_eq ?_
  rw [← add_mul,hrs,one_mul]

theorem cap_interior {ρ A : ℝ} (hr : 0 < ρ) (less : A < C)
    (buffers : ∀ i ≤ N, BufferAt U (moves n) (spacing n) (traceAt u p i) ρ)
    (edges : ∀ i < N, EdgeRegular (moves n) (spacing n) A
      (mid (traceAt u p (i+1)) (traceAt u p i))) :
    p ∈ interior (capBody U N u C) := by
  rw [capBody,interior_inter]
  refine ⟨path_interior hr (fun i => ?_),mem_interior_iff_mem_nhds.mpr ?_⟩
  · have hi : atNode N i.val = i := Fin.ext (min_eq_left (Nat.le_of_lt_succ i.isLt))
    simpa only [traceAt,hi] using buffers i.val (Nat.le_of_lt_succ i.isLt)
  · have each (i : Fin N) (a : Fin 3) (j : Grid n) : ∀ᶠ q in 𝓝 p,
        ‖pathEdge u i a j q‖ ≤ C * spacing n := by
      have gt : ‖pathEdge u i a j p‖ < C * spacing n :=
        (edges i.val i.isLt a j).trans_lt
          (mul_lt_mul_of_pos_right less (Repair.ProductWords.step_pos _))
      exact ((pathEdge_cont u i a j).norm.continuousAt.eventually
        (gt_mem_nhds gt)).mono fun _ hl => le_of_lt hl
    exact eventually_all.mpr fun i => eventually_all.mpr fun a => eventually_all.mpr (each i a)

#print axioms cap_compact
#print axioms cap_convex
#print axioms cap_interior
end EMKG.Full.Selector
