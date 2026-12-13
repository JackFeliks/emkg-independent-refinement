import RegSeedShift
import GravityData

/-! Initial spatial differences for every original smooth corrected seed.
The exact correction shape controls the charge perturbation and converts the
existing nodal Gauss sampling estimate to an observed increment estimate. -/

noncomputable section
namespace EMKG.Full
open Set Filter PositiveStep
open scoped Topology Real
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 24576

namespace SeedEdge
open Repair.Projection

/-- Scalar charge perturbation bound, restated from the private estimate
in GaussCorrection for the amplitude recovered from the observed RMS. -/
private theorem source_change (e C M B d σ t h : ℝ) (p φ : Repair.Projection.Plane)
    (hC : 0 ≤ C) (_hM : 0 ≤ M) (hh : 0 < h) (hh' : h ≤ 1) (hs : σ^2 = 1)
    (ht : |t| ≤ Real.sqrt C * h^2) (hp : |p.2| ≤ M) (hφ : |φ.1| ≤ M)
    (hd : |d + e * charge p φ| ≤ B * h^2) :
    |d + e * charge (changeP p (1,0) t) (changePhi φ (1,0) σ t)| ≤
      (B + |e| * (Real.sqrt C * (M+M) + C)) * h^2 := by
  have ha : |σ| = 1 := by
    have H := sq_abs σ
    nlinarith [abs_nonneg σ]
  have hl : |Repair.Projection.slope p φ (1,0) σ| ≤ M+M := by
    simp only [Repair.Projection.slope,Repair.Projection.charge,one_mul,mul_zero,zero_mul,neg_zero,zero_add,add_zero,mul_one]
    exact (abs_add_le _ _).trans (add_le_add hφ (by rw [abs_mul,ha,one_mul]; exact hp))
  have ht2 : t^2 ≤ C*h^2 := by
    have H := pow_le_pow_left₀ (abs_nonneg t) ht 2
    rw [sq_abs,mul_pow,Real.sq_sqrt hC] at H
    exact H.trans (mul_le_mul_of_nonneg_left
      (by have hs' : h^2 ≤ 1 := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_left hs' (sq_nonneg h)]) hC)
  have heq : d + e * charge (changeP p (1,0) t) (changePhi φ (1,0) σ t) =
      (d + e * charge p φ) + e * (t * Repair.Projection.slope p φ (1,0) σ + σ * t^2) := by
    rw [point_charge p φ _ (by norm_num [sqNorm])]
    ring
  rw [heq]
  apply (abs_add_le _ _).trans
  rw [add_mul,abs_mul e]
  have hb : |t * Repair.Projection.slope p φ (1,0) σ + σ * t^2| ≤
      (Real.sqrt C * (M+M) + C) * h^2 := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,ha,one_mul,abs_of_nonneg (sq_nonneg t)]
    have H := mul_le_mul ht hl (abs_nonneg _) (by positivity)
    rw [add_mul, mul_right_comm (Real.sqrt C)]
    exact add_le_add H ht2
  exact add_le_add hd (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hb (abs_nonneg _))

theorem gauss_edges {e A B M : ℝ} {n : ℕ} {v y : Phase (Grid n)}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hM : 0 ≤ M) (small : spacing n ≤ 1)
    (start : GaussStart e A v y)
    (bound : ∀ x, |(v.2.2.2 x).2| ≤ M ∧ |(v.2.1.2 x).1| ≤ M)
    (raw : ∀ x, |Repair.Midpoint.Gauge.density (moves n) (spacing n) e v.2 x| ≤
      B * spacing n ^ 2)
    (i : Fin 3) :
    observedRms (moves n) (spacing n) (Selector.translate (Repair.ProductWords.axis (n+1) i)
      (y-v) - (y-v)) ≤ 2*(B + |e| * (Real.sqrt A * (M+M) + A)) * spacing n ^ 3 := by
  obtain ⟨σ,t,u,hs,_,rfl⟩ := start.form
  have hp : 0 < spacing n := Repair.ProductWords.step_pos _
  have ht := amplitude _ _ _ _ _ hA start.initial
  refine electric_increment v σ t u _ (by positivity) ?_ i
  intro x
  have exactG := start.exactGauss x
  rw [adjusted_density, corrected_divergence] at exactG
  have prior := raw x
  rw [sample_density] at prior
  have hx := source_change e A M B _ σ t _ _ _ hA hM hp small hs ht
    (bound x).1 (bound x).2 prior
  have eq : lap (axis (n+1)) u x / spacing n ^ 2 =
      -(divE (axis (n+1)) (spacing n) v.2.2.1 x +
      e * charge (changeP (v.2.2.2 x) (1,0) t) (changePhi (v.2.1.2 x) (1,0) σ t)) := by
    linarith only [exactG]
  rw [(div_eq_iff (pow_ne_zero 2 hp.ne')).mp eq, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg (spacing n))]
  exact (mul_le_mul_of_nonneg_right hx (sq_nonneg _)).trans_eq (by ring)
end SeedEdge

namespace Geometry.Charged.Jets.Cauchy
open Physical ADM ADM.Bridge SmoothLimit ConstraintContact Algebra
variable {κ e μ T A : ℝ} {b f : Fields} {seed : Seed}

theorem Corrected.edges (H : Corrected e b A seed) (S : Spacetime κ e μ T b f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ i : Fin 3,
      observedRms (moves n) (spacing n) (Selector.translate (Repair.ProductWords.axis (n+1) i)
        (seed n - samplePhase f n 0) - (seed n - samplePhase f n 0)) ≤ C * spacing n ^ 3 := by
  obtain ⟨B,hB,K⟩ := gauss_sampling e 0 f S.regular S.periodic
  have hc : IsCompact (Icc (0:ℝ) 0 ×ˢ cube) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn
    (S.regular.p.continuous.snd.prodMk S.regular.φ.continuous.fst).continuousOn
  let L := max 0 M
  have hL : 0 ≤ L := le_max_left _ _
  have hA := H.1
  refine ⟨2*(B + |e| * (Real.sqrt A * (L+L) + A)), by positivity, ?_⟩
  filter_upwards [H.2,K,spacing_limit.eventually_lt_const zero_lt_one] with n hn hk hh
  rw [← S.eq.samples] at hn
  refine SeedEdge.gauss_edges hA hB hL hh.le hn ?_ ?_
  · intro x
    have V : ‖((f.p (0,location n x)).2,(f.φ (0,location n x)).1)‖ ≤ L :=
      (hM (0,location n x) ⟨⟨le_rfl,le_rfl⟩,location_box n x⟩).trans (le_max_right _ _)
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs] at V
    exact max_le_iff.mp V
  · intro x
    have Z := (S.constraints.actual 0 ⟨le_rfl,S.pos.le⟩ (location n x)).2.2
    simpa only [Z,sub_zero] using hk 0 ⟨le_rfl,le_rfl⟩ x

#print axioms SeedEdge.gauss_edges
#print axioms Corrected.edges
end Geometry.Charged.Jets.Cauchy
end EMKG.Full
