import TorusLimitRate
import TorusPick
/-! The grid Taylor remainder gives the derivative of the simultaneous limit. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Torus
open Set Filter
open scoped ContDiff Topology Real
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 24576
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {n : ℕ} {Ω : Set E} {H : E → E → E → ℝ} {A : E → Axis → E → E} {g : E → E}
variable {r : ℝ} {K : Set E} {d : Spatial → E}
open SmoothLimit Metric
variable [FiniteDimensional ℝ E] {u v : Family E}

theorem UniformJets.taylor (B : UniformJets r u) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (-r) r, ∀ x y : Spatial,
      ‖out u (t,y) - out u (t,x) - ∑ i, (y i-x i) • out (front i u) (t,x)‖ ≤
        C * ‖y-x‖^2 := by
  obtain ⟨M,p,D⟩ := B.uniform
  refine ⟨9 * M,by positivity,?_⟩
  intro t ht x y
  have P (i : Axis) := ((B.derivGrid [i]).point ht x).const_smul (y i-x i)
  have L := (((B.point ht y).sub (B.point ht x)).sub
    (tendsto_finsetSum Finset.univ (fun i _ => P i))).norm
  have h := spacing_limit.mono_left tail_le
  have R : Tendsto (fun n => 9*M*(‖y-x‖ + spacing n)^2 + 3*M*spacing n)
      tailFilter (𝓝 (9*M*‖y-x‖^2)) := by
    simpa using ((((h.const_add ‖y-x‖).pow 2).const_mul (9*M)).add (h.const_mul (3*M)))
  exact le_of_tendsto_of_tendsto L R (Eventually.of_forall fun n =>
    pick_taylor p.le _ (D n t ht).2.1 (D n t ht).2.2 x y)

omit [FiniteDimensional ℝ E] in
theorem axis_sub (x : Spatial) (i : Axis) (s : ℝ) (W : Axis → E) :
    ∑ j : Axis, ((x + Pi.single i s : Spatial) j - x j) • W j = s • W i := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [Pi.single_eq_of_ne h]
  · simp

theorem UniformJets.secants (B : UniformJets r u) (x : Spatial) (i : Axis) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (-r) r, ∀ s : ℝ, 0 < s →
    (‖out u (t,x + Pi.single i s) - out u (t,x) - s • out (front i u) (t,x)‖ ≤ C*s^2) ∧
    ∀ n : ℕ, ‖evalGrid u n (t,x + Pi.single i s) - evalGrid u n (t,x) -
      s • evalGrid (front i u) n (t,x)‖ ≤ C*(s+spacing n)^2 + C*spacing n := by
  obtain ⟨M,p,D⟩ := B.uniform
  obtain ⟨L,hL,S⟩ := B.taylor
  refine ⟨L+9*M,by positivity,?_⟩
  intro t ht s hs
  have e : ‖x + Pi.single i s - x‖ = s := by
    rw [add_sub_cancel_left,Pi.norm_single,Real.norm_eq_abs,abs_of_pos hs]
  constructor
  · have H := S t ht x (x + Pi.single i s)
    rw [axis_sub x i s (fun j => out (front j u) (t,x)),e] at H
    exact H.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  · intro n
    have H := pick_taylor p.le _ (D n t ht).2.1 (D n t ht).2.2 x (x + Pi.single i s)
    rw [axis_sub x i s (fun j => delta n j (u n t) (pick n x)),e] at H
    exact H.trans (add_le_add (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (by linarith) (spacing_pos n).le))

end EMKG.Full.Geometry.Charged.Jets.Torus
