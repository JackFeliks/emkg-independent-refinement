import PathBody
import OrbitField
import RadialPath

/-! No equivariance of an algebraic solver is needed. A path fixed point
of the projected integral equation is symmetric. Each increment then
uses exactly the canonical differential of the original Hamiltonian. -/
noncomputable section
namespace EMKG.Full.Selector
open Set Filter PositiveStep Relative EMKG.Full.Algebra
open Repair.Midpoint (mid)
open Repair.ProductWords (axis)
open scoped ContDiff Topology Real
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
variable {κ e μ T k : ℝ} {U : Region} {n N : ℕ}

def atNode (N i : ℕ) : Fin (N+1) := ⟨min i N, Nat.lt_succ_of_le (min_le_right _ _)⟩

def traceAt (u : Phase (Grid n)) (p : History n N) (i : ℕ) : Phase (Grid n) :=
  u + p (atNode N i)

def accumulate (u : Phase (Grid n)) (k : ℝ) (V : Phase (Grid n) → Phase (Grid n))
    (p : History n N) : History n N :=
  fun i => ∑ j ∈ Finset.range i.val, k • V (mid (traceAt u p (j+1)) (traceAt u p j))

theorem accumulate_cont (u : Phase (Grid n)) (V : Phase (Grid n) → Phase (Grid n))
    (cv : ContinuousOn V {z | Inside (moves n) (spacing n) U z}) (k : ℝ) (N : ℕ) :
    ContinuousOn (accumulate u k V) (pathBody U N u) := by
  refine continuousOn_pi.mpr fun i => continuousOn_finsetSum _ fun j _ =>
    continuousOn_const.smul (cv.comp (f := fun p => mid (traceAt u p (j+1)) (traceAt u p j))
      ?_ ?_)
  · unfold traceAt mid
    fun_prop
  · intro p h
    exact inside_mid _ _ _ _ _ (h _) (h _)

theorem scaled_eq {u : Phase (Grid n)} {a : Fin 3} {p : History n N} {l : ℝ}
    {V : Phase (Grid n) → Phase (Grid n)} (sv : ∀ z, AxisInvariant a (V z))
    (can : ∀ z, Inside (moves n) (spacing n) U z → AxisInvariant a z →
      Canonical (H (moves n) (spacing n) κ e μ) omega z (V z))
    (hu : AxisInvariant a u) (hp : p ∈ pathBody U N u) (eq : p = l • accumulate u k V p) :
    let x := traceAt u p
    x 0 = u ∧ (∀ i ≤ N, Inside (moves n) (spacing n) U (x i)) ∧
    (∀ i ≤ N, AxisInvariant a (x i)) ∧
    ∀ i < N, Update (moves n) (spacing n) κ e μ (l*k) (x i) (x (i+1)) := by
  let x := traceAt u p
  let w := fun j => V (mid (x (j+1)) (x j))
  have eval (i : ℕ) (hi : i ≤ N) : x i = u + l • ∑ j ∈ Finset.range i, k • w j := by
    have r := congrFun eq (atNode N i)
    have hval : (atNode N i).val = i := min_eq_left hi
    simp only [Pi.smul_apply,accumulate,hval] at r
    exact congrArg (u + ·) r
  have ini : x 0 = u := by rw [eval 0 (Nat.zero_le _),Finset.range_zero,Finset.sum_empty,smul_zero,add_zero]
  have step (i : ℕ) (hi : i < N) : x (i+1) - x i = (l*k) • w i := by
    rw [eval (i+1) hi,eval i hi.le,Finset.sum_range_succ,smul_add,smul_smul]
    abel
  have ins (i : ℕ) : Inside (moves n) (spacing n) U (x i) := hp _
  have symm (i : ℕ) (hi : i ≤ N) : AxisInvariant a (x i) := by
    induction i with
    | zero => rw [ini]; exact hu
    | succ i ih =>
      have si := ih (Nat.le_of_succ_le hi)
      have wi : AxisInvariant a (w i) := sv _
      rw [show x (i+1) = (l*k) • w i + x i from sub_eq_iff_eq_add.mp (step i hi)]
      intro z
      change (l*k) • site (w i) (moves n a z) + site (x i) (moves n a z) =
        (l*k) • site (w i) z + site (x i) z
      rw [wi z,si z]
  exact ⟨ini,fun i _ => ins i,symm,fun i hi =>
    ⟨w i,step i hi,can _ (inside_mid _ _ _ _ _ (ins i) (ins (i+1)))
      (axis_mid a (symm (i+1) hi) (symm i hi.le))⟩⟩

/-- An a priori estimate on arbitrary in-chart runs for all shorter
steps suffices. Such runs need not be assumed to exist. -/
theorem symmetric_run (U : Region) (κ e μ k : ℝ) (he : e ≠ 0)
    (a : Fin 3) (N : ℕ) (u : Phase (Grid n)) (hu : AxisInvariant a u)
    {ρ : ℝ} (hr : 0 < ρ) (init : BufferAt U (moves n) (spacing n) u ρ)
    (bound : ∀ l ∈ Ioc (0:ℝ) 1, ∀ x : ℕ → Phase (Grid n), x 0 = u →
      (∀ i ≤ N, Inside (moves n) (spacing n) U (x i)) →
      (∀ i < N, Update (moves n) (spacing n) κ e μ (l*k) (x i) (x (i+1))) →
      ∀ i ≤ N, BufferAt U (moves n) (spacing n) (x i) ρ) :
    ∃ x : ℕ → Phase (Grid n), x 0 = u ∧ (∀ i ≤ N, Inside (moves n) (spacing n) U (x i)) ∧
      (∀ i ≤ N, AxisInvariant a (x i)) ∧
      ∀ i < N, Update (moves n) (spacing n) κ e μ k (x i) (x (i+1)) := by
  obtain ⟨V,cv,sv,can⟩ := axis_field (n:=n) a κ e μ he U
  have start : pathBody U N u ∈ 𝓝 0 := by
    apply mem_interior_iff_mem_nhds.mp
    apply path_interior hr
    simpa only [Pi.zero_apply,add_zero,forall_const] using fun _ : Fin (N+1) => init
  have interior_run (p : History n N) (hp : p ∈ pathBody U N u)
      (l : ℝ) (hl : l ∈ Ioc (0:ℝ) 1) (eq : p = l • accumulate u k V p) :
      p ∈ interior (pathBody U N u) := by
    obtain ⟨ini,ins,_,run⟩ := scaled_eq sv can hu hp eq
    apply path_interior hr
    intro i
    have z := bound l hl _ ini ins run i.val (Nat.le_of_lt_succ i.isLt)
    have h : atNode N i.val = i := Fin.ext (min_eq_left (Nat.le_of_lt_succ i.isLt))
    unfold traceAt at z
    rwa [h] at z
  obtain ⟨p,hp,eq⟩ := radial_path (path_compact U N u) (path_convex U N u)
    start _ (accumulate_cont u V cv k N) interior_run
  refine ⟨traceAt u p,?_⟩
  have e1 : p = (1:ℝ) • accumulate u k V p := by simpa only [one_smul] using eq
  simpa only [one_mul] using scaled_eq sv can hu hp e1

#print axioms symmetric_run
end EMKG.Full.Selector
