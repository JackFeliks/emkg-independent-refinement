import PhysicalStage

/-! Uniform equivalence and motion of the finite-band physical energy.
The same Fourier family controls all cutoffs, including the zero band.
The difference estimate is bilinear and does not lose a derivative. -/
noncomputable section
namespace EMKG.Uniform.Torus
open Projection MeasureTheory Full Full.CoupledSymbol Series
open Physical (q N)
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

namespace Family
variable {α ι : Type} [Fintype α] {s n : ℕ} {C A κ e m : ℝ} {δ : ι → ι → ℝ}
  {j : ι → Spatial → OJet} {b : Module.Basis α ℝ State}
  (p : Family (s+1) δ j κ e m b A)

theorem form_pair (t : ι) (z y : SpaceN α n) :
    p.form t n z y = inner ℝ (multiplier (op (p.metric t)) (extend (mode n) z))
      (extend (mode n) y) := adj (mode n) _ y

theorem form_symmetric (mom : Moment C) (t : ι) (z y : SpaceN α n) :
    p.form t n z y = p.form t n y z := by
  rw [p.form_pair,p.form_pair,real_inner_comm (extend (mode n) y),
    real_inner_comm (extend (mode n) z),p.metric_pair mom,p.metric_pair mom]
  apply integral_congr_ae
  filter_upwards with xb
  exact CoupledSymbol.swap κ e m _ (p.chart.pos t (unwrap xb.1))
    (p.chart.lapse t (unwrap xb.1)) _ _

theorem form_upper (mom : Moment C) (t : ι) (z y : SpaceN α n) :
    |p.form t n z y| ≤ C*A*‖z‖*‖y‖ := by
  have h := (multiplier_spec (op (p.metric t)) mom p.chart.hs p.hA (p.hm t).1.2).1
  rw [p.form_pair]
  have dom := (multiplier (op (p.metric t))).le_of_opNorm_le h (extend (mode n) z)
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [norm_extend _ (mode_inj n) y]
  rw [norm_extend _ (mode_inj n) z] at dom
  exact mul_le_mul_of_nonneg_right dom (norm_nonneg _)

theorem metric_sub (mom : Moment C) (t w : ι) (u : Ambient (Fibre α)) :
    multiplier (op (p.metric t)) u - multiplier (op (p.metric w)) u =
      multiplier (op (p.metric t)-op (p.metric w)) u := by
  have a := (multiplier_spec _ mom p.chart.hs p.hA (p.hm t).1.2).2
  have b := (multiplier_spec _ mom p.chart.hs p.hA (p.hm w).1.2).2
  have d := (multiplier_spec _ mom p.chart.hs (p.dm t w).1 (p.dm t w).2).2
  apply lp.ext
  funext k
  exact ((a u k).sub (b u k)).unique (d u k)

theorem difference (mom : Moment C) (t w : ι) (z y : SpaceN α n) :
    |p.form t n z y - p.form w n z y| ≤ C*A*δ t w*‖z‖*‖y‖ := by
  rw [p.form_pair,p.form_pair,← inner_sub_left,p.metric_sub mom]
  have h := (multiplier_spec _ mom p.chart.hs (p.dm t w).1 (p.dm t w).2).1
  have dom := (multiplier (op (p.metric t)-op (p.metric w))).le_of_opNorm_le h (extend (mode n) z)
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [norm_extend _ (mode_inj n) y,mul_assoc C A]
  rw [norm_extend _ (mode_inj n) z] at dom
  exact mul_le_mul_of_nonneg_right dom (norm_nonneg _)

theorem bounds (hκ : κ ≠ 0) (mom : Moment C) (K : Set OJet) (hc : IsCompact K)
    (hp : ∀ z ∈ K, (q z.1.1).PosDef) (hn : ∀ z ∈ K, 0 < N z.1.1)
    (ht : ∀ z ∈ K, Timelike z.1.1) (hk : ∀ t x, j t x ∈ K) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (t : ι),
      (∀ z, c*‖z‖^2 ≤ p.form t n z z) ∧
      (∀ z y, p.form t n z y ≤ C*A*‖z‖*‖y‖) ∧
      (∀ z y, p.form t n z y = p.form t n y z) ∧
      (∀ w z, |p.form t n z z - p.form w n z z| ≤ C*A*δ t w*‖z‖^2) := by
  obtain ⟨c,hc',lower⟩ := p.positive hκ mom K hc hp hn ht hk
  refine ⟨c,hc',fun n t => ⟨?_,fun z y => (le_abs_self _).trans (p.form_upper mom t z y),
    p.form_symmetric mom t,?_⟩⟩
  · intro z
    have le := lower t (extend (mode n) z)
    rw [norm_extend _ (mode_inj n)] at le
    rw [p.form_pair,real_inner_comm]
    exact le
  · intro w z
    rw [pow_two,← mul_assoc]
    exact p.difference mom t w z z

#print axioms form_pair
#print axioms form_symmetric
#print axioms form_upper
#print axioms metric_sub
#print axioms difference
#print axioms bounds
end Family
end EMKG.Uniform.Torus
