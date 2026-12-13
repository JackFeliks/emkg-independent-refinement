import PhysicalFamily
import GravityCoercive

/-! Discharge the two physical identities of Projection.Data on one
common synthesis space, with simultaneous upper and lower bounds. -/
noncomputable section
namespace EMKG.Uniform.Torus
open Projection MeasureTheory Full Full.CoupledSymbol Series
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192
variable {α ι : Type} [Fintype α] {s : ℕ} {C A : ℝ} {δ : ι → ι → ℝ}
  {j : ι → Spatial → OJet}

open Physical (I q N)
open TimeRef
namespace Family
variable {κ e m L : ℝ} {b : Module.Basis α ℝ State} {n : ℕ}

variable (p : Family s δ j κ e m b A)

def limitCost (s : ℕ) (C A : ℝ) := max A (max (C*A) (gain C s * A * A))

theorem metric_pair (mom : Moment C) (t : ι) (u v : Ambient (Fibre α)) :
    inner ℝ u (multiplier (op (p.metric t)) v) =
      ∫ xb : Point × Bool, S κ e m (j t (unwrap xb.1)) (decode b u xb) (decode b v xb)
        ∂(μ.prod Measure.count) := by
  rw [(p.hm t).pair p.chart.hs mom]
  exact integral_congr_ae (Filter.Eventually.of_forall fun xb => (decode_pair _ _ _ _ _ _ _ xb).symm)

def data (hκ : κ ≠ 0) (mom : Moment C) (big : limitCost s C A ≤ L) (t : ι) :
    Data (Fibre α) s C A L where
  R := rotation α
  M := op (p.metric t)
  β := fun a => op (p.field t a)
  cap := rotation_cap
  skew := rotation_skew
  commM := rotation_comm _
  commB := fun _ => rotation_comm _
  hb := p.hA
  le := (le_max_left _ _).trans big
  coeff := (le_max_of_le_right (le_max_left _ _)).trans big
  inc := (le_max_of_le_right (le_max_right _ _)).trans big
  sobM := (p.hm t).1.2
  sobB := fun a => (p.hf t a).1.2
  κ := κ
  e := e
  μ := m
  hκ := hκ
  X := Point × Bool
  ν := μ.prod Measure.count
  j := fun xb => j t (unwrap xb.1)
  hp := Filter.Eventually.of_forall fun _ => p.chart.pos _ _
  hn := Filter.Eventually.of_forall fun _ => p.chart.lapse _ _
  eval := decode b
  metric := p.metric_pair mom t
  field := fun a => decode_field b (fun x => BLinear κ e m (j t x) (MatterSymbol.axis a))
    (p.hf t a) p.chart.hs mom

theorem positive (hκ : κ ≠ 0) (mom : Moment C) (K : Set OJet) (hc : IsCompact K)
    (hp : ∀ z ∈ K, (q z.1.1).PosDef) (hn : ∀ z ∈ K, 0 < N z.1.1)
    (ht : ∀ z ∈ K, Timelike z.1.1)
    (hk : ∀ t x, j t x ∈ K) :
    ∃ c > 0, ∀ t (u : Ambient (Fibre α)), c*‖u‖^2 ≤
      inner ℝ u (multiplier (op (p.metric t)) u) := by
  obtain ⟨c,hc',h⟩ := lower κ e m hκ K hc hp hn ht b
  exact ⟨c,hc',fun t => h _ (hk t) _ ((p.hm t).product_action p.chart.hs mom)⟩

#print axioms metric_pair
#print axioms data
#print axioms positive
end Family
end EMKG.Uniform.Torus
