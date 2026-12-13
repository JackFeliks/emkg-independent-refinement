import DirectLimit

/-! The cellwise affine error estimate covers every physical time.
At the final time we take the right endpoint of the last cell. -/
noncomputable section
namespace EMKG.Full.PositiveStep
open Set Relative
open Repair.Midpoint.Gauge (Shifts)
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192

theorem ControlOnCells.slab {G : Type} [Fintype G] {T : Shifts G}
    {h k e ε : ℝ} {N : ℕ} {x : ℕ → Phase G} {f : ℝ → Phase G}
    (c : ControlOnCells T h k e ε N x f) (hn : 0 < N) (hk : 0 < k) :
    ∀ t ∈ Icc 0 ((N:ℝ)*k), ∃ i < N, ∃ θ ∈ Icc (0:ℝ) 1, t = i*k+θ*k ∧
      observedRms T h (affine θ (x i) (x (i+1)) - f t) ≤ ε := by
  intro t ht
  obtain ⟨i,hi,θ,hθ,eq⟩ : ∃ i < N, ∃ θ ∈ Icc (0:ℝ) 1, t = i*k+θ*k := by
    rcases lt_or_eq_of_le ht.2 with lt | last
    · let j := ⌊t/k⌋₊
      have lo : (j:ℝ) ≤ t/k := Nat.floor_le (div_nonneg ht.1 hk.le)
      have hi : t/k < (j:ℝ)+1 := Nat.lt_floor_add_one _
      have hj : j < N := Nat.cast_lt.mp (lo.trans_lt ((div_lt_iff₀ hk).mpr lt))
      refine ⟨j,hj,t/k-j,⟨sub_nonneg.mpr lo,by linarith only [hi]⟩,?_⟩
      rw [sub_mul,div_mul_cancel₀ _ hk.ne',add_sub_cancel]
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      refine ⟨j,Nat.lt_succ_self j,1,⟨zero_le_one,le_rfl⟩,?_⟩
      rw [last,Nat.cast_succ,add_mul]
  refine ⟨i,hi,θ,hθ,eq,?_⟩
  rw [eq]
  exact c.2 i hi θ hθ

#print axioms ControlOnCells.slab
end EMKG.Full.PositiveStep
