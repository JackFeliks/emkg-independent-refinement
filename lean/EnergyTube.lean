import Metric
import Speed
import TemporalConsistency

/-! Replace the previous scalar Pairing certificate by separate Fourier
identities for the metric and each velocity. No postulated one-sided
power, commutator, or derivative remainder bound occurs in this input. -/
noncomputable section
namespace EMKG.Uniform
open TimeRef
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

def Realizes (s : ℕ) (m C L : ℝ) (M : Form V) (z v u : V) (w : W) : Prop :=
  ∃ (ι H Y : Type) (_ : Fintype ι) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
    (_ : NormedAddCommGroup Y) (_ : InnerProductSpace ℝ Y) (p : Core ι H Y (s+1) m C L)
    (I : V →ₗᵢ[ℝ] Modes ι H) (d : Stage p (I z)),
    (∀ a b, M a b = inner ℝ (p.P (p.S (p.E (I a)))) (I b)) ∧
    I v = p.J (p.field d.M d.u d.f) ∧ I u = p.J (p.field d.N d.v d.g) ∧
    ‖w‖ = ‖d.weakField‖ ∧ Size (s+1) p.x (fun j => ‖d.u j‖) L ∧ Size s p.x (fun j => ‖d.f j‖) L

def stageCost (s : ℕ) (C L : ℝ) :=
  cost (s+1) C L + 2 * (cost (s+1) C L)^2

omit [NormedSpace ℝ W] in
theorem Realizes.energy {s : ℕ} {m C L : ℝ} {M : Form V} {z v u : V} {w : W}
    (hs : 4 ≤ s) (hm : 0 < m) (hc : 1 ≤ C) (hL : 0 ≤ L) (mom : Moment C)
    (rep : Realizes s m C L M z v u w) :
    M z (v-u) ≤ stageCost s C L * ‖z‖^2 ∧ ‖w‖ ≤ speedCost s C L := by
  obtain ⟨ι,H,Y,_,_,_,_,_,p,I,d,metric,vv,uu,weak,smooth,src⟩ := rep
  constructor
  · rw [metric,map_sub,vv,uu,← map_sub]
    simpa only [LinearIsometry.norm_map,stageCost] using
      d.power (Nat.le_succ_of_le hs) hm hc hL mom
  · rw [weak]
    exact d.speed hs (zero_le_one.trans hc) hL mom smooth src

structure Local (s : ℕ) (m C L : ℝ) (F : V → V) (M : V → Form V) (weak : V →ₗ[ℝ] W)
    (y : ℕ → V) (N : ℕ) (c B r : ℝ) : Prop where
  node : ∀ i ≤ N, ∀ e : V, ‖e‖ ≤ 3*r → Nonempty (MetricData M weak (y i+e) c B 0)
  stage : ∀ i < N, ∀ z : V, ‖z‖ ≤ r →
    let a := avg (y i) (y (i+1))
    let w := a+z
    Nonempty (MetricData M weak w c B 1) ∧ Realizes s m C L (M w) z (F w) (F a) (weak (F w))
  cont : ∀ i < N, ContinuousOn (fun z => F (avg (y i) (y (i+1))+z)) (Metric.closedBall 0 r)

theorem Local.tube {s N : ℕ} {m k C L c B A r : ℝ}
    {F : V → V} {M : V → Form V} {weak : V →ₗ[ℝ] W} {y : ℕ → V}
    (hs : 4 ≤ s) (hm : 0 < m) (hc : 1 ≤ C) (hL : 0 ≤ L) (mom : Moment C)
    (hk : 0 < k) (sk : k * (B+speedCost s C L) ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (loc : Local s m C L F M weak y N c B r) (path : Consistency F y N k A) :
    Tube F M weak y N k c (B+speedCost s C L) (stageCost s C L) (A+A^2+A) r := by
  have g := gain_nonneg (zero_le_one.trans hc) s
  have le : B ≤ B + speedCost s C L := le_add_of_nonneg_right (by unfold speedCost; positivity)
  refine ⟨?_,?_,loc.cont,consistency_bound hk hA path⟩
  · intro i hi e he
    obtain ⟨p⟩ := loc.node i hi e he
    exact p.bounds.1 e
  intro i hi z hz
  obtain ⟨⟨p⟩,rep⟩ := loc.stage i hi z hz
  obtain ⟨lower,upper,sym,lip⟩ := p.bounds
  obtain ⟨energy,speed⟩ := rep.energy hs hm hc hL mom
  refine ⟨lower z,fun v => (upper z v).trans ?_,sym,energy,
    speed.trans (le_add_of_nonneg_left hB),?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right le (norm_nonneg _)) (norm_nonneg _)
  · intro v hv e
    exact (lip v (hv.trans sk) e).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right le (norm_nonneg _)) (sq_nonneg _))

#print axioms Realizes.energy
#print axioms Local.tube
end EMKG.Uniform
