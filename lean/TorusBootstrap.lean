import TorusBootstrapLow
import TorusHigh

/-! All spatial orders on one time interval. The m-th energy bounds
the low jets needed to propagate order m+1, without reducing the radius.
All constants may depend on the order, never on the number of grid points. -/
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
variable {r : ℝ} {u : Family E}

theorem energy_step (P : Symmetrized Ω H A g)
    (hc : IsCompact K) (hi : K ⊆ Ω)
    (hd : ContDiff ℝ ∞ d) (hp : FieldPeriodic (fun z => d z.2)) (ha : ∀ x, d x ∈ K)
    (hr : 0 < r) (Z : Centered r K A g d u)
    {m : ℕ} (hm : 8 ≤ m) (lower : EnergyBound r H m u) :
    EnergyBound r H (m+1) u := by
  obtain ⟨B,hB,L⟩ := lower
  obtain ⟨M,hM,W⟩ := total_pointwise P hc hi hB
  obtain ⟨C,hC,R⟩ := total_rate P hc hi (m:=m+1) (by omega) hM
  obtain ⟨I,hI,H0⟩ := total_initial P hc hi hd hp ha (m+1)
  refine ⟨I * Real.exp (C*r),by positivity,?_⟩
  intro n
  obtain ⟨_,init,eq,range⟩ := Z n
  have start : total n H (m+1) (u n 0) ≤ I := by rw [init]; exact H0 n
  exact grow (Y:=fun s => total n H (m+1) (u n s)) hI hC
    (show -r ∈ Icc (-r) 0 from ⟨le_rfl,neg_nonpos.mpr hr.le⟩) ⟨hr.le,le_rfl⟩ start
    (fun t h => R n (u n) t (eq t h) (range t h)
      (fun w hw => W n m (u n t) (range t h) (L n t h) w (by omega)))

theorem all_orders (P : Symmetrized Ω H A g)
    (hc : IsCompact K) (hi : K ⊆ Ω)
    (hd : ContDiff ℝ ∞ d) (hp : FieldPeriodic (fun z => d z.2)) (ha : ∀ x, d x ∈ K)
    (hr : 0 < r) (Z : Centered r K A g d u)
    (base : EnergyBound r H 8 u) : UniformJets r u := by
  have high (m : ℕ) (hm : 8 ≤ m) : EnergyBound r H m u := by
    induction m, hm using Nat.le_induction with
    | base => exact base
    | succ m hm ih => exact energy_step P hc hi hd hp ha hr Z hm ih
  intro w
  obtain ⟨B,hB,L⟩ := high (w.length+8) (by omega)
  obtain ⟨M,hM,W⟩ := total_pointwise P hc hi hB
  exact ⟨M,hM,fun n t h => W n (w.length+8) (u n t) ((Z n).2.2.2 t h)
    (L n t h) w (by omega)⟩

theorem uniform_solutions (P : Symmetrized Ω H A g)
    (hd : ContDiff ℝ ∞ d) (hp : FieldPeriodic (fun z => d z.2)) (ha : ∀ x, d x ∈ Ω) :
    ∃ (r : ℝ) (K : Set E) (u : Family E), 0 < r ∧ IsCompact K ∧ K ⊆ Ω ∧
      (∀ n, ContDiff ℝ ∞ (u n) ∧ u n 0 = sample n d ∧
        (∀ t ∈ Icc (-r) r, Evolves n A g (u n) t) ∧
        (∀ t ∈ Icc (-r) r, ∀ x, u n t x ∈ K)) ∧ UniformJets r u := by
  obtain ⟨r,K,u,hr,hc,hi,start,Z,E⟩ := centered_low P hd hp ha
    (fun _ hc hi _ hm _ hM => total_rate P hc hi hm hM)
  exact ⟨r,K,u,hr,hc,hi,Z,all_orders P hc hi hd hp start hr Z E⟩

#print axioms energy_step
#print axioms all_orders
#print axioms uniform_solutions
end EMKG.Full.Geometry.Charged.Jets.Torus
