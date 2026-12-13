import OrbitAxisBase
import VectorField

/-! A continuous projected vector field with image in the fixed subspace.
On symmetric input the Hamiltonian field itself has the symmetry by
nondegeneracy, so projection does not change the equation there. -/
noncomputable section
namespace EMKG.Full.Selector
open EMKG.Full.Algebra Relative PositiveStep
open Repair.Midpoint (mid)
open Repair.ProductWords (axis)
open scoped Real
open Finset
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192
variable {n : ℕ}

def axisSection (a : Fin 3) (z : Grid n) : Grid n :=
  fun i => if i = a then 0 else z i

def axisProject (n : ℕ) (a : Fin 3) : Phase (Grid n) →ₗ[ℝ] Phase (Grid n) where
  toFun x := fromSites fun z => site x (axisSection a z)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem axisProject_image (a : Fin 3) (x : Phase (Grid n)) :
    AxisInvariant a (axisProject n a x) := by
  intro j
  change site x (axisSection a (j + axis (n+1) a)) = site x (axisSection a j)
  apply congrArg (site x)
  funext i
  by_cases hi : i = a
  · simp [axisSection,hi]
  · simp [axisSection,hi,axis]

theorem axisProject_fixed (a : Fin 3) {x : Phase (Grid n)} (hx : AxisInvariant a x) :
    axisProject n a x = x := by
  change fromSites (fun z => site x (axisSection a z)) = fromSites (site x)
  apply congrArg fromSites
  funext z
  have inv (m : ℕ) : site x (z + m • axis (n+1) a) = site x z := by
    induction m with
    | zero => rw [zero_smul,add_zero]
    | succ m ih =>
      rw [succ_nsmul,← add_assoc]
      exact (hx _).trans ih
  have eq : axisSection a z = z + (-z a).val • axis (n+1) a := by
    funext b
    by_cases hb : b = a
    · subst b
      simp only [axisSection,if_true,axis,Pi.single_eq_same,Pi.smul_apply,Pi.add_apply]
      simp only [nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val,add_neg_cancel]
    · simp [axisSection,hb,axis]
  rw [eq,inv]

theorem axis_velocity (a : Fin 3) {κ e μ : ℝ} (he : e ≠ 0) {x v : Phase (Grid n)}
    (hx : AxisInvariant a x)
    (hc : Canonical (H (moves n) (spacing n) κ e μ) omega x v) :
    AxisInvariant a v := by
  have inv (i : Grid n) : site x (axis (n+1) a + i) = site x i := by
    rw [add_comm]
    exact hx i
  have hs : 0 < spacing n := Repair.ProductWords.step_pos _
  have h := translate_canonical (axis (n+1) a) hs.ne' he hc
  rw [translate_fixed _ inv] at h
  have eq : translate (axis (n+1) a) v = v := by
    apply sub_eq_zero.mp
    apply omega_nondegenerate
    intro w
    rw [omega_sub]
    exact sub_eq_zero.mpr ((h w).unique (hc w))
  intro i
  change site v (i + axis (n+1) a) = site v i
  rw [add_comm,← translate_site,eq]

theorem axis_field (a : Fin 3) (κ e μ : ℝ) (he : e ≠ 0) (U : Region) :
    ∃ V : Phase (Grid n) → Phase (Grid n),
      ContinuousOn V {z | Inside (moves n) (spacing n) U z} ∧
      (∀ z, AxisInvariant a (V z)) ∧
      ∀ z, Inside (moves n) (spacing n) U z → AxisInvariant a z →
        Canonical (H (moves n) (spacing n) κ e μ) omega z (V z) := by
  obtain ⟨W,hw,hc⟩ := field_exists (moves n) (spacing n) κ e μ U
  refine ⟨fun z => axisProject n a (W z),?_,fun _ => axisProject_image a _,?_⟩
  · exact (axisProject n a).continuous_of_finiteDimensional.comp_continuousOn hw
  · intro z hz hinv
    dsimp only
    rw [axisProject_fixed a (axis_velocity a he hinv (hc z hz))]
    exact hc z hz

#print axioms axis_field
end EMKG.Full.Selector
