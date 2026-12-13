import Iteration

/-! A common time threshold for iteration, norm control and the strict
stage margin. No spatial resolution or dimension occurs in its choice. -/
noncomputable section
namespace EMKG.TimeRef
open EMKG.Full.PositiveStep
open Filter Topology

theorem time_small {c C D r t : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ k : ℝ, 0 ≤ k → k ≤ δ →
      let R := rmsFactor c C (2*D) 0 1 t
      k*((2*D)/c + (2*D)*1) ≤ 1/2 ∧ R*k^2 ≤ r ∧
      C*r*(R*k^2)+k/2*(D*(r^2+(k^2)^2)) < c*r^2 := by
  let R := rmsFactor c C (2*D) 0 1 t
  let a := (2*D)/c + (2*D)*1
  let b := fun k : ℝ => C*r*(R*k^2)+k/2*(D*(r^2+(k^2)^2))
  have local_bound (f : ℝ → ℝ) (u : ℝ) (cont : Continuous f) (small : f 0 < u) :
      ∀ᶠ k : ℝ in 𝓝 0, f k < u :=
    cont.continuousAt.eventually (gt_mem_nhds small)
  have window : ∀ᶠ k : ℝ in 𝓝 0, k*a < 1/2 ∧ R*k^2 < r ∧ b k < c*r^2 := by
    refine (local_bound (fun k => k*a) (1/2) (by fun_prop) (by norm_num)).and ?_
    refine (local_bound (fun k => R*k^2) r (by fun_prop) (by simpa using hr)).and ?_
    exact local_bound b _ (by unfold b; fun_prop) (by simp [b]; positivity)
  obtain ⟨δ,hd,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp window
  have atδ : δ*a < 1/2 ∧ R*δ^2 < r ∧ b δ < c*r^2 :=
    hs (show δ ∈ Metric.closedBall (0 : ℝ) δ by simp [Real.norm_eq_abs,abs_of_pos hd])
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have ha : 0 ≤ a := by unfold a; positivity
  refine ⟨δ,hd,?_⟩
  intro k hk kd
  have sq := pow_le_pow_left₀ hk kd 2
  refine ⟨(mul_le_mul_of_nonneg_right kd ha).trans atδ.1.le,
    (mul_le_mul_of_nonneg_left sq hR).trans atδ.2.1.le,?_⟩
  apply lt_of_le_of_lt _ atδ.2.2
  change b k ≤ b δ
  unfold b
  gcongr

#print axioms time_small
end EMKG.TimeRef
