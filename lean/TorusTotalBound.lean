import TorusTotal
import TorusEnergyDerivative
import TorusJet
import TorusSample
import TorusTameSize
import TorusEmbed

/-! Initial sampled energies are bounded uniformly in n at each order.
A bound on one energy supplies pointwise control two orders lower. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Torus
open Set Filter Metric
open scoped ContDiff Topology NNReal Real
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 24576
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {n : ℕ} {Ω : Set E} {H : E → E → E → ℝ} {A : E → Axis → E → E} {g : E → E}

variable {K : Set E} {d : Spatial → E}

variable [FiniteDimensional ℝ E]

theorem total_initial (P : Symmetrized Ω H A g) (hc : IsCompact K) (hi : K ⊆ Ω)
    (hd : ContDiff ℝ ∞ d) (hp : FieldPeriodic (fun z => d z.2)) (ha : ∀ x, d x ∈ K) (m : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, total n H m (sample n d) ≤ B := by
  obtain ⟨C,c,S⟩ := sample_bound hd hp m
  obtain ⟨_,L,_,l,J⟩ := energy_coercive P hc hi
  refine ⟨1 + ∑ _w ∈ words m, L * C^2,by positivity,?_⟩
  intro n
  apply add_le_add_right
  refine Finset.sum_le_sum fun w hw => ?_
  apply ((J n _ _ (fun x => ha (location n x))).2).trans
  apply mul_le_mul_of_nonneg_left _ l.le
  exact (Tame.mean_le (fun x => pow_le_pow_left₀ (norm_nonneg _) (S n w (mem_words.mp hw) x) 2)).trans_eq
    (Tame.mean_const n _)

theorem total_continuous (P : Symmetrized Ω H A g) (m : ℕ) {u : ℝ → Grid n → E} {t : ℝ}
    (eq : Evolves n A g u t) (inside : ∀ x, u t x ∈ Ω) :
    ContinuousAt (fun s => total n H m (u s)) t := by
  unfold total energy mean
  refine tendsto_const_nhds.add (tendsto_finsetSum _ fun w _ =>
    tendsto_const_nhds.mul (tendsto_finsetSum _ fun x _ => ?_))
  exact (EnergyForms.time_derivative P (hasDerivAt_pi.mp eq x)
    (hasDerivAt_pi.mp (jet_deriv eq w) x) (inside x)).continuousAt

theorem total_pointwise (P : Symmetrized Ω H A g) (hc : IsCompact K) (hi : K ⊆ Ω)
    {B : ℝ} (hB : 0 < B) :
    ∃ M : ℝ, 0 < M ∧ ∀ (n m : ℕ) (u : Grid n → E), (∀ x,u x ∈ K) →
      total n H m u ≤ B → ∀ w : List Axis, w.length + 2 ≤ m →
      ∀ x, ‖jet n w u x‖ ≤ M := by
  obtain ⟨L,hL,C⟩ := total_control P hc hi
  have E := embedConstant_pos
  refine ⟨Real.sqrt (embedConstant * (L*B)),by positivity,?_⟩
  intro n m u ha h w hw x
  have J (v : List Axis) (hv : v.length ≤ 2) : mass n (jet n v (jet n w u)) ≤ L*B := by
    rw [← jet_append]
    refine (le_add_of_nonneg_left zero_le_one).trans
      (((C n m u ha).2 _ ?_).trans (mul_le_mul_of_nonneg_left h hL.le))
    rw [List.length_append]
    omega
  exact Real.le_sqrt_of_sq_le (embed_bound n (jet n w u) (L*B) (by positivity) J x)

#print axioms total_initial
#print axioms total_continuous
#print axioms total_pointwise
end EMKG.Full.Geometry.Charged.Jets.Torus
