import DirectLimit

/-! The coordinatewise affine change of variables from the unit cube
to the closed unit ball for the sup norm works in every finite dimension. -/
noncomputable section
namespace EMKG.Full.Length
open Set
set_option maxHeartbeats 1800000

theorem cube_transfer
    (fp : ∀ n : ℕ, ∀ f : C(↥{v : Fin n → ℝ | 0 ≤ v ∧ v ≤ 1},
        ↥{v : Fin n → ℝ | 0 ≤ v ∧ v ≤ 1}), ∃ x, f x = x) :
    ∀ n : ℕ, ∀ g : (Fin n → ℝ) → (Fin n → ℝ), ContinuousOn g (Metric.closedBall 0 1) →
      MapsTo g (Metric.closedBall 0 1) (Metric.closedBall 0 1) →
      ∃ q ∈ Metric.closedBall 0 1, g q = q := by
  intro n g hg hm
  let S := {v : Fin n → ℝ | 0 ≤ v ∧ v ≤ 1}
  let d : S → Fin n → ℝ := fun x i => 2 * x.val i - 1
  let e : (Fin n → ℝ) → Fin n → ℝ := fun y i => (y i + 1) / 2
  have hd : Continuous d := continuous_pi fun i =>
    (continuous_const.mul ((continuous_apply i).comp continuous_subtype_val)).sub continuous_const
  have he : Continuous e := by unfold e; fun_prop
  have into (x : S) : d x ∈ Metric.closedBall 0 1 := by
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hl : 0 ≤ x.val i := x.property.1 i
    have hu : x.val i ≤ 1 := x.property.2 i
    rw [Real.norm_eq_abs,abs_le]
    unfold d
    constructor <;> linarith
  have back (x : S) : e (g (d x)) ∈ S := by
    have b := hm (into x)
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one] at b
    have c (i : Fin n) : -1 ≤ g (d x) i ∧ g (d x) i ≤ 1 := by
      simpa only [Real.norm_eq_abs,abs_le] using b i
    constructor
    · intro i
      change 0 ≤ (g (d x) i + 1) / 2
      linarith [(c i).1]
    · intro i
      change (g (d x) i + 1) / 2 ≤ 1
      linarith [(c i).2]
  let f : C(↥S, ↥S) :=
    ⟨fun x => ⟨e (g (d x)), back x⟩,
      (he.comp (hg.comp_continuous hd into)).subtype_mk back⟩
  obtain ⟨x,hx⟩ := fp n f
  refine ⟨d x,into x,?_⟩
  funext i
  have eq : (g (d x) i + 1) / 2 = x.val i :=
    congrArg (fun y : S => y.val i) hx
  change g (d x) i = 2 * x.val i - 1
  linarith

#print axioms cube_transfer
end EMKG.Full.Length
