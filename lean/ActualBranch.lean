import ActualInside

noncomputable section
namespace EMKG.Full.Selector
open Set Filter PositiveStep PreQ Metric
open Repair.Midpoint (mid)
open Repair.Midpoint.Gauge (Shifts)
open scoped NNReal ContDiff Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 24576
variable {G : Type} [Fintype G]

variable {T : Shifts G} {h κ e μ k l r M δ : ℝ} {x : Phase G}

/-- Every distinct root moves strictly more than twice as far as the
selected root. No regularity is required at the other root. -/
theorem Selected.gap (s : Selected T h κ e μ k x r M)
    {y : Phase G} (hy : Update T h κ e μ k x y) (ne : y ≠ pick T h κ e μ k x) :
    2 * ‖pick T h κ e μ k x - x‖ < ‖y - x‖ := by
  have far : r < ‖y-x‖ := lt_of_not_ge (fun le => ne (s.unique y le hy))
  linarith only [s.near, far]

/-- Selection criterion in the phase norm, over all exact updates.
No observation of the continuum trajectory is used. -/
theorem Selected.nearest (s : Selected T h κ e μ k x r M) (y : Phase G) :
    y = pick T h κ e μ k x ↔ Update T h κ e μ k x y ∧
      ∀ w, Update T h κ e μ k x w → ‖y-x‖ ≤ ‖w-x‖ := by
  constructor
  · intro eq
    rw [eq]
    refine ⟨s.step,?_⟩
    intro w hw
    by_cases hw' : w = pick T h κ e μ k x
    · exact hw' ▸ le_rfl
    · linarith only [s.gap hw hw',norm_nonneg (pick T h κ e μ k x - x)]
  · rintro ⟨hy,le⟩
    by_contra ne
    linarith only [s.gap hy ne,le _ s.step,norm_nonneg (pick T h κ e μ k x - x)]

theorem Selected.change_step (s : Selected T h κ e μ k x r M)
    (t : Selected T h κ e μ l x r M) :
    ‖pick T h κ e μ k x - pick T h κ e μ l x‖ ≤ (2*M) * ‖k-l‖ := by
  have b := t.residual (pick T h κ e μ k x)
    (by linarith only [s.near,norm_nonneg (pick T h κ e μ k x - x)])
  rw [Step.residual,s.eqn,← sub_smul,norm_smul] at b
  refine b.trans ?_
  rw [mul_right_comm 2 M, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left s.speed
    (norm_nonneg _)) (by norm_num)

theorem continuous_step {I : Set ℝ} (hM : 0 < M)
    (sel : ∀ k ∈ I, Selected T h κ e μ k x r M) :
    ContinuousOn (fun k => pick T h κ e μ k x) I := by
  have lip : LipschitzOnWith (⟨2*M,by positivity⟩ : ℝ≥0)
      (fun k => pick T h κ e μ k x) I :=
    lipschitzOnWith_iff_norm_sub_le.mpr (fun k hk l hl =>
      (sel k hk).change_step (sel l hl))
  exact lip.continuousOn

/-- Continuation without jumping. An arbitrary continuous graph of exact
updates starting at step zero cannot leave the selected branch. -/
theorem no_jump (hr : 0 < r)
    (sel : ∀ k ∈ Icc 0 δ, Selected T h κ e μ k x r M)
    (y : ℝ → Phase G) (cy : ContinuousOn y (Icc 0 δ))
    (upd : ∀ k ∈ Icc 0 δ, Update T h κ e μ k x (y k)) :
    ∀ k ∈ Icc 0 δ, y k = pick T h κ e μ k x := by
  intro k hk
  have z : y 0 = x := by
    obtain ⟨v,hv,_⟩ := upd 0 ⟨le_rfl,hk.1.trans hk.2⟩
    rw [zero_smul] at hv
    exact sub_eq_zero.mp hv
  apply (sel k hk).unique _ _ (upd k hk)
  by_contra! h
  have incl : Icc (0:ℝ) k ⊆ Icc 0 δ := Icc_subset_Icc le_rfl hk.2
  have c : ContinuousOn (fun j => ‖y j - x‖) (Icc 0 k) :=
    ((cy.mono incl).sub continuousOn_const).norm
  obtain ⟨j,hj,hj'⟩ := intermediate_value_Icc hk.1 c
    (show r ∈ Icc ‖y 0 - x‖ ‖y k - x‖ from ⟨by simpa only [z,sub_self,norm_zero] using hr.le,h.le⟩)
  have heq : ‖y j - x‖ = r := hj'
  have s := sel j (incl hj)
  rw [s.unique _ heq.le (upd j (incl hj))] at heq
  linarith only [s.near,hr,heq]

/-- The selected signed-step profile has the true Hamiltonian derivative
at zero, at fixed spatial resolution. -/
theorem initial_derivative (T : Shifts G) (h κ e μ : ℝ) (x : Phase G)
    (dx : ContDiffAt ℝ 2 (Full.H T h κ e μ) x) :
    HasDerivAt (fun k => pick T h κ e μ k x) (rhs T h κ e μ x) 0 := by
  obtain ⟨r,δ,M,_,hd,hm,sel⟩ :=
    compact T h κ e μ {x} isCompact_singleton (by simpa using dx)
  let p := fun k => pick T h κ e μ k x
  have s (k : ℝ) (hk : k ∈ Icc (-δ) δ) : Selected T h κ e μ k x r M :=
    sel x (mem_singleton x) k (abs_le.mpr hk)
  have h0 : (0:ℝ) ∈ Icc (-δ) δ := ⟨neg_nonpos.mpr hd.le,hd.le⟩
  have p0 : p 0 = x := by
    have e := (s 0 h0).eqn
    rw [zero_smul] at e
    exact sub_eq_zero.mp e
  have I : Icc (-δ) δ ∈ 𝓝 0 := Icc_mem_nhds (by linarith) hd
  have cp : ContinuousAt p 0 := (continuous_step hm s).continuousAt I
  have cont : ContinuousAt (fun k => mid (p k) x) 0 := by unfold mid; fun_prop
  have df : ContDiffAt ℝ 1 (rhs T h κ e μ) x := by
    change ContDiffAt ℝ 1 ((raiseOmega (G:=G)) ∘ fderiv ℝ (Full.H T h κ e μ)) x
    exact (raiseOmega (G:=G)).contDiff.contDiffAt.comp x
      (dx.fderiv_right (m:=1) (by norm_num))
  have cm : Tendsto (fun k => mid (p k) x) (𝓝 0) (𝓝 x) := by
    simpa only [p0,Step.mid_self] using cont.tendsto
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine ((df.continuousAt.tendsto.comp cm).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds I] with k hk hi
  change rhs T h κ e μ (mid (p k) x) = k⁻¹ • (p (0+k) - p 0)
  rw [zero_add,p0]
  have ek : p k - x = k • rhs T h κ e μ (mid (p k) x) := (s k hi).eqn
  rw [ek, inv_smul_smul₀ (show k ≠ 0 from hk)]

#print axioms Selected.nearest
#print axioms no_jump
#print axioms initial_derivative
end EMKG.Full.Selector
