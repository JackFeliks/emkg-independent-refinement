import SmallRaw
import FourierData

/-! A common compact range for weak trials. The norm bound controls
all jet coordinates. A separate centered spectral bound keeps the
configuration in the admissible part of the chart. -/
noncomputable section
namespace EMKG.Uniform.Torus.Family
open Projection Full Full.CoupledSymbol Series TimeRef
open Physical (q N V)
open PositiveStep (lattice lattice_spec)
open GravityEquation (rebuild)
set_option maxHeartbeats 6200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
variable {α : Type} [Fintype α] {s n : ℕ}

theorem trial_norm_bound (b : Module.Basis α ℝ State) (hs : 4 ≤ s)
    (z : SpaceN α n) {B : ℝ} (hz : ‖z‖ ≤ B) (x : Spatial) :
    ‖trial b s z x‖ ≤ ‖rebuild‖ * ∑ i, lattice * B * ‖b i‖ := by
  refine (rebuild.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  unfold readState
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul,Real.norm_eq_abs]
  have bd := (component_cap ((profile_bound s z).mono hz) i).absolute lattice_spec.2 hs x
  exact mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm _).trans
    ((norm_tsum_le_tsum_norm bd.1).trans bd.2)) (norm_nonneg _)

theorem gravity_sup_bound {ι : Type} {δ : ι → ι → ℝ} {w : ι → Spatial → State} {R : ℝ}
    (h : Variation.VC s δ w) (hs : 4 ≤ s) (center : V)
    (size : ∀ t, Cap s (gravitySpectrum center (w t)) R) (t : ι) (x : Spatial) :
    ‖(rebuild (w t x)).1.1 - center‖ ≤ (10*lattice)*R := by
  have cfg (i : Fin 10) : Controlled s δ (fun v y => (rebuild (w v y)).1.1 i - center i) :=
    (h (gravityCoordinate i)).sub (.const (center i)) hs
  have hL : 0 ≤ lattice := zero_le_one.trans lattice_spec.1
  have hR := (size t).1
  have bd := (size t).absolute lattice_spec.2 hs x
  have pt (i : Fin 10) : ‖((rebuild (w t x)).1.1 - center) i‖ ≤ lattice * R := by
    obtain ⟨_,_,_,_,_,_,ev⟩ := scalar_source hs (cfg i)
    let L : Raw →L[ℂ] ℂ := ContinuousLinearMap.proj i
    have eq : synth (gravitySpectrum center (w t)) x i =
        ((rebuild (w t x)).1.1 i - center i : ℝ) := by
      change L (synth (gravitySpectrum center (w t)) x) = _
      unfold synth
      rw [L.map_tsum bd.1.of_norm]
      exact ev t x
    change ‖(rebuild (w t x)).1.1 i - center i‖ ≤ _
    rw [← Complex.norm_real,← eq]
    exact (norm_le_pi_norm _ i).trans ((norm_tsum_le_tsum_norm bd.1).trans bd.2)
  apply le_of_sq_le_sq _ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2]
  refine (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (pt i) 2).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  nlinarith [sq_nonneg (lattice*R)]

theorem safe_compact (b : Module.Basis α ℝ State) (s : ℕ) {W : Sets α} {B R : ℝ}
    (hs : 4 ≤ s) (hB : 0 ≤ B) (bounded : ∀ n z, z ∈ W n → ‖z‖ ≤ B)
    (center : V) (size : ∀ n z, z ∈ W n →
      Cap (s+1) (gravitySpectrum center (poly b (s+1) z)) R)
    (safe : ∀ X, ‖X-center‖ ≤ (10*lattice)*R →
      (q X).PosDef ∧ 0 < N X ∧ Timelike X) : Nonempty (CompactRange W b (s+1)) := by
  let L := ‖rebuild‖ * ∑ i, lattice * B * ‖b i‖
  let M := {z : OJet | ‖z.1.1 - center‖ ≤ (10*lattice)*R}
  have closed : IsClosed M := isClosed_le (by fun_prop) continuous_const
  have ord : 4 ≤ s+1 := by omega
  have jet := trial_control (N₀:=fun t : Index W => t.1) (atIndex W) b ord hB
    (fun t => bounded _ _ t.2.property)
  have hc : Variation.VC (s+1) (gap W) (fun t => poly b (s+1) (atIndex W t)) := by
    have obs := jet.map GravityEquation.extract.toLinearMap
    simp only [ContinuousLinearMap.coe_coe,trial_extract] at obs
    exact obs
  refine ⟨⟨Metric.closedBall (0:OJet) L ∩ M,(isCompact_closedBall _ _).inter_right closed,
    fun z hz => (safe _ hz.2).1,fun z hz => (safe _ hz.2).2.1,fun z hz => (safe _ hz.2).2.2,?_⟩⟩
  intro t x
  refine ⟨?_,gravity_sup_bound hc ord center (fun v => size _ _ v.2.property) t x⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  exact trial_norm_bound b ord _ (bounded _ _ t.2.property) x

#print axioms trial_norm_bound
#print axioms gravity_sup_bound
#print axioms safe_compact
end EMKG.Uniform.Torus.Family
