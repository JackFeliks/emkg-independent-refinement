import Trajectory

/-! Initial reference clearance and speed bounds imply domain membership
at every node of both paths. This argument assumes the steps exist and
does not use a mesh condition, compactness or a lower bound on spacing. -/
noncomputable section
namespace EMKG.Full.PositiveStep
open Relative
open Repair.Midpoint.Gauge (Shifts)

set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 24576

variable {G : Type} [Fintype G]

def BufferAt (U : Region) (T : Shifts G) (h : ℝ) (u₀ : Phase G) (δ : ℝ) : Prop :=
  ∀ i z, ‖z - slots (base h) (J T h) u₀ i‖ ≤ δ → z ∈ U.S

variable {U : Region} {T : Shifts G} {h κ e μ L k M δ : ℝ}
  {N : ℕ} {x u : ℕ → Phase G}

/-- A bound for the distance travelled at a single site from the initial
observation. It applies to both the numerical path and the reference. -/
theorem travel_bound (hk : 0 ≤ k)
    (sec : ∀ j < N, ∃ a : Phase G, x (j+1) - x j = k • a ∧ ∀ i, ‖J T h i a‖ ≤ L)
    (j : ℕ) (hj : j ≤ N) (i : G) :
    ‖slots (base h) (J T h) (x j) i - slots (base h) (J T h) (x 0) i‖ ≤
      (j:ℝ)*k*L := by
  let z (m : ℕ) := slots (base h) (J T h) (x m) i
  change ‖z j - z 0‖ ≤ _
  induction j with
  | zero => simp
  | succ j ih =>
    have prev : j < N := hj
    obtain ⟨a,step,cap⟩ := sec j prev
    have d : ‖z (j+1) - z j‖ ≤ k*L := by
      unfold z slots
      rw [add_sub_add_left_eq_sub, ← map_sub, step, map_smul, norm_smul,
        Real.norm_of_nonneg hk]
      exact mul_le_mul_of_nonneg_left (cap i) hk
    refine (norm_sub_le_norm_sub_add_norm_sub _ (z j) _).trans
      ((add_le_add d (ih prev.le)).trans_eq ?_)
    rw [Nat.cast_succ]
    ring

/-- Neither the canonical equations nor the size of the residual is
needed here. Only the two increment identities and observed speeds enter. -/
theorem inside_of_speed (buffer : BufferAt U T h (u 0) δ)
    (initial : ∀ i, ‖J T h i (x 0-u 0)‖ ≤ δ/2) (hL : 0 ≤ L) (hk : 0 ≤ k)
    (time : (N:ℝ)*k*L ≤ δ/2)
    (steps : ∀ i < N, StepData T h κ e μ L (x i) (x (i+1)) (u i) (u (i+1)) k M) :
    (∀ i ≤ N, Inside T h U (x i)) ∧ (∀ i ≤ N, Inside T h U (u i)) := by
  have bound (j : ℕ) (hj : j ≤ N) : (j:ℝ)*k*L ≤ δ/2 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hj) hk) hL).trans time
  constructor
  · intro j hj i
    have d := travel_bound (x := x) (T := T) (h := h) (L := L) hk (N := N)
      (fun r hr => by
        obtain ⟨a,_,_,ha,_,_,_,_,_,cap,_⟩ := steps r hr
        exact ⟨a,ha,cap⟩) j hj i
    have d₀ : ‖slots (base h) (J T h) (x 0) i - slots (base h) (J T h) (u 0) i‖ ≤ δ/2 := by
      rw [slots,slots,add_sub_add_left_eq_sub,← map_sub]
      exact initial i
    apply buffer i
    refine (norm_sub_le_norm_sub_add_norm_sub _ (slots (base h) (J T h) (x 0) i) _).trans ?_
    exact (add_le_add (d.trans (bound j hj)) d₀).trans_eq (by ring)
  · intro j hj i
    have d := travel_bound (x := u) (T := T) (h := h) (L := L) hk (N := N)
      (fun r hr => by
        obtain ⟨_,_,a,_,ha,_,_,_,cap,_⟩ := steps r hr
        exact ⟨a,ha,cap⟩) j hj i
    have b : 0 ≤ δ/2 := le_trans (by positivity) time
    exact buffer i _ ((d.trans (bound j hj)).trans (by linarith))

#print axioms travel_bound
#print axioms inside_of_speed
end EMKG.Full.PositiveStep
