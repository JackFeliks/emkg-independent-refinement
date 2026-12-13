import JetReduction
import WavePower

/-!
# From the canonical field to the positive wave estimate

A fixed real linear functional selects one component. Taking it to be
each of the ten Euclidean coordinate projections covers the full jet.
In the difference of two trajectories the wave coefficients are those of
the first trajectory. The coefficient differences multiply spatial
derivatives of the second, or reference, trajectory.
-/
noncomputable section
namespace Repair.JetVariation
open Repair.Wave Repair.Energy Finset
variable {G : Type*} (T : I → Equiv.Perm G) (a : ℝ) (H : Coeff) (L : Wave)
  (m : G → V → ℝ) (q p : ℝ → G → V) (t : ℝ) (π : V →L[ℝ] ℝ)

def metricField (X : G → V) : Metric G := fun i j x => L.c i j (X x)
def shiftField (X : G → V) : Shift G := fun i x => L.β i (X x)

def waveState (s : ℝ) : State G where
  w x := π (W T a H L (q s) (p s) x)
  y i x := π (Y T a (q s) x i)
  z i x := π (Z T a (q s) x i)

def waveSource : State G where
  w x := π (remainderW T a H L m (q t) (p t) x)
  y i x := π (∑ j, commD (T i) a (transportOp L (q t) j) (fun b => Y T a (q t) b j) x)
  z i x := π (∑ j, commR (T i) a (transportOp L (q t) j) (fun b => Y T a (q t) b j) x)

/-- A sampled trajectory has the canonical tangents derived in
hamiltonian_variation. The configuration coefficients are regular and
satisfy the pointwise algebraic matching conditions. -/
structure CanonicalAt : Prop where
  qrate : ∀ b, HasDerivAt (fun s => q s b) (xdot T a H (q t) (p t) b) t
  prate : ∀ b, HasDerivAt (fun s => p s b) (pdot T a H m (q t) (p t) b) t
  regular : ∀ b, Regular H (q t b)
  matter : ∀ b, DifferentiableAt ℝ (m b) (q t b)
  gauge : ∀ b i, DifferentiableAt ℝ (L.A i) (q t b)
  algebra : ∀ b, Match H L (q t b)

set_option maxHeartbeats 1500000 in
theorem canonical_evolution (ht : Commuting T) (h : CanonicalAt T a H L m q p t) :
    EvolutionAt (waveState T a H L q p π)
      (rhs T a (metricField L (q t)) (shiftField L (q t))
        (waveState T a H L q p π t) (waveSource T a H L m q p t π)) t := by
  constructor
  · intro x
    have hw := w_path_reduced T a H L m q p t x h.qrate (h.prate x) (h.regular x).dK
      (h.gauge x) (h.algebra x) ht
    apply (π.hasFDerivAt.comp_hasDerivAt t hw).congr_deriv
    simp only [waveState, waveSource, rhs, advect, metricField, shiftField, D, R, d, r,
      map_sub, map_add, map_sum, map_smul, smul_eq_mul]
  · intro i x
    have hy := y_path_reduced T a H L q p t x i h.qrate h.algebra ht
    apply (π.hasFDerivAt.comp_hasDerivAt t hy).congr_deriv
    simp only [waveState, waveSource, rhs, advect, shiftField, D, d,
      map_sub, map_add, map_sum, map_smul, smul_eq_mul]
    abel
  · intro i x
    have hz := z_path_reduced T a H L q p t x i h.qrate h.algebra ht
    apply (π.hasFDerivAt.comp_hasDerivAt t hz).congr_deriv
    simp only [waveState, waveSource, rhs, advect, shiftField, D, R, d, r,
      map_sub, map_add, map_sum, map_smul, smul_eq_mul]
    abel

def difference (u v : State G) : State G where
  w x := u.w x - v.w x
  y i x := u.y i x - v.y i x
  z i x := u.z i x - v.z i x

/-- No derivative of the error enters this source from the principal part. -/
def differenceSource (c c₀ : Metric G) (β β₀ : Shift G) (v f g : State G) : State G where
  w x := advect T a (β - β₀) v.w x +
    (∑ i, ∑ j, (c i j x - c₀ i j x) * D (T i) a (v.y j) x) -
    (∑ i, (c i i x - c₀ i i x) * R (T i) a (v.z i) x) + (f.w x - g.w x)
  y i x := advect T a (β - β₀) (v.y i) x + (f.y i x - g.y i x)
  z i x := advect T a (β - β₀) (v.z i) x + (f.z i x - g.z i x)

private theorem advect_diff (β β₀ : Shift G) (u v : G → ℝ) (x : G) :
    advect T a β u x - advect T a β₀ v x =
      advect T a β (fun b => u b - v b) x + advect T a (β - β₀) v x := by
  unfold advect
  rw [← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [D, Pi.sub_apply]
  ring

theorem difference_evolution (c c₀ : Metric G) (β β₀ : Shift G) (u v : ℝ → State G)
    (f g : State G) (hu : EvolutionAt u (rhs T a c β (u t) f) t)
    (hv : EvolutionAt v (rhs T a c₀ β₀ (v t) g) t) :
    EvolutionAt (fun s => difference (u s) (v s))
      (rhs T a c β (difference (u t) (v t)) (differenceSource T a c c₀ β β₀ (v t) f g)) t := by
  constructor
  · intro x
    apply ((hu.w x).fun_sub (hv.w x)).congr_deriv
    have hd (i j : I) : D (T i) a (fun b => (u t).y j b - (v t).y j b) x =
        D (T i) a ((u t).y j) x - D (T i) a ((v t).y j) x := by unfold D; ring
    have hr (i : I) : R (T i) a (fun b => (u t).z i b - (v t).z i b) x =
        R (T i) a ((u t).z i) x - R (T i) a ((v t).z i) x := by unfold R; ring
    simp only [rhs, differenceSource, difference, hd, hr, mul_sub, sub_mul, sum_sub_distrib]
    linear_combination advect_diff T a β β₀ (u t).w (v t).w x
  · intro i x
    apply ((hu.y i x).fun_sub (hv.y i x)).congr_deriv
    simp only [rhs, differenceSource, difference, D]
    linear_combination advect_diff T a β β₀ ((u t).y i) ((v t).y i) x
  · intro i x
    apply ((hu.z i x).fun_sub (hv.z i x)).congr_deriv
    simp only [rhs, differenceSource, difference, R]
    linear_combination advect_diff T a β β₀ ((u t).z i) ((v t).z i) x


variable (v : ℝ → State G) (c₀ : Metric G) (β₀ : Shift G) (g : State G)

/-- The reference may include a nonzero consistency defect in g. -/
theorem canonical_difference (ht : Commuting T) (h : CanonicalAt T a H L m q p t)
    (hv : EvolutionAt v (rhs T a c₀ β₀ (v t) g) t) :
    EvolutionAt (fun s => difference (waveState T a H L q p π s) (v s))
      (rhs T a (metricField L (q t)) (shiftField L (q t))
        (difference (waveState T a H L q p π t) (v t))
        (differenceSource T a (metricField L (q t)) c₀ (shiftField L (q t)) β₀
          (v t) (waveSource T a H L m q p t π) g)) t :=
  difference_evolution T a t _ _ _ _ _ _ _ _ (canonical_evolution T a H L m q p t π ht h) hv

def metricRate : Metric G :=
  fun i j x => fderiv ℝ (L.c i j) (q t x) (xdot T a H (q t) (p t) x)

theorem canonical_energy_bound [Fintype G] {K : ℝ} (ht : Commuting T)
    (h : CanonicalAt T a H L m q p t)
    (hv : EvolutionAt v (rhs T a c₀ β₀ (v t) g) t)
    (hc : ∀ i j x, DifferentiableAt ℝ (L.c i j) (q t x))
    (hb : Bounds T a (metricField L (q t)) (metricRate T a H L q p t)
      (shiftField L (q t)) K) :
    deriv (fun s => energy (metricField L (q s))
      (difference (waveState T a H L q p π s) (v s))) t ≤
      164 * K * (normSq (difference (waveState T a H L q p π t) (v t)) +
        normSq (differenceSource T a (metricField L (q t)) c₀ (shiftField L (q t)) β₀
          (v t) (waveSource T a H L m q p t π) g)) := by
  apply differential_bound T a (fun s => metricField L (q s)) _ _
    (fun s => difference (waveState T a H L q p π s) (v s)) _ t hb
  · intro i j x
    exact (hc i j x).hasFDerivAt.comp_hasDerivAt t (h.qrate x)
  · exact canonical_difference T a H L m q p t π v c₀ β₀ g ht h hv

open scoped RealInnerProductSpace

/-- Canonical dynamics in variational form. This condition only refers
to the original Hamiltonian, the trajectory, and independent test fields. -/
structure HamiltonianAt [Fintype G] : Prop where
  qdiff : ∀ b, DifferentiableAt ℝ (fun s => q s b) t
  pdiff : ∀ b, DifferentiableAt ℝ (fun s => p s b) t
  identity : ∀ U Q : G → V,
    HasDerivAt (fun τ : ℝ => hamiltonian T a H m
      (fun x => q t x + τ • U x) (fun x => p t x + τ • Q x))
      (∑ x, (⟪deriv (fun s => q s x) t, Q x⟫ - ⟪deriv (fun s => p s x) t, U x⟫)) 0

theorem canonical_of_variation [Fintype G] (h : HamiltonianAt T a H m q p t)
    (hr : ∀ b, Regular H (q t b)) (hm : ∀ b, DifferentiableAt ℝ (m b) (q t b))
    (ha : ∀ b i, DifferentiableAt ℝ (L.A i) (q t b)) (halg : ∀ b, Match H L (q t b)) :
    CanonicalAt T a H L m q p t := by
  classical
  have he (U Q : G → V) := (h.identity U Q).unique
    (hamiltonian_variation T a H m (q t) (p t) U Q hr hm)
  refine ⟨?_, ?_, hr, hm, ha, halg⟩
  · intro b
    apply (h.qdiff b).hasDerivAt.congr_deriv
    apply ext_inner_right ℝ
    intro w
    simpa [apply_ite] using he (fun _ => 0) (fun x => if x = b then w else 0)
  · intro b
    apply (h.pdiff b).hasDerivAt.congr_deriv
    apply ext_inner_right ℝ
    intro w
    simpa [apply_ite, sum_neg_distrib] using he (fun x => if x = b then w else 0) (fun _ => 0)

/-- Direct estimate from the variational law for the full jet sum.
No reduced equation or derivative of an energy is an input. -/
theorem hamiltonian_energy_bound [Fintype G] {K : ℝ} (ht : Commuting T)
    (h : HamiltonianAt T a H m q p t)
    (hr : ∀ b, Regular H (q t b)) (hm : ∀ b, DifferentiableAt ℝ (m b) (q t b))
    (ha : ∀ b i, DifferentiableAt ℝ (L.A i) (q t b)) (halg : ∀ b, Match H L (q t b))
    (hv : EvolutionAt v (rhs T a c₀ β₀ (v t) g) t)
    (hc : ∀ i j x, DifferentiableAt ℝ (L.c i j) (q t x))
    (hb : Bounds T a (metricField L (q t)) (metricRate T a H L q p t)
      (shiftField L (q t)) K) :
    deriv (fun s => energy (metricField L (q s))
      (difference (waveState T a H L q p π s) (v s))) t ≤
      164 * K * (normSq (difference (waveState T a H L q p π t) (v t)) +
        normSq (differenceSource T a (metricField L (q t)) c₀ (shiftField L (q t)) β₀
          (v t) (waveSource T a H L m q p t π) g)) :=
  canonical_energy_bound T a H L m q p t π v c₀ β₀ g ht
    (canonical_of_variation T a H L m q p t h hr hm ha halg) hv hc hb

section Interval
open Set
variable (matter : ℝ → G → V → ℝ) (ref source : ℝ → Fin 10 → State G)
  (cRef : ℝ → Metric G) (βRef : ℝ → Shift G)

def jetError (s : ℝ) (k : Fin 10) : State G :=
  difference (waveState T a H L q p (EuclideanSpace.proj k) s) (ref s k)

def jetForcing (s : ℝ) (k : Fin 10) : State G :=
  differenceSource T a (metricField L (q s)) (cRef s) (shiftField L (q s)) (βRef s)
    (ref s k) (waveSource T a H L (matter s) q p s (EuclideanSpace.proj k)) (source s k)

set_option maxHeartbeats 1500000 in
/-- Simultaneous estimate for all ten components. The final analytic input
is an aggregate bound on the explicit forcing, allowing cross-coupling. -/
theorem hamiltonian_trajectory_bound [Fintype G] (ω : Fin 10 → ℝ) {μ K A ε τ : ℝ}
    (ht : Commuting T) (hω : ∀ k, 0 ≤ ω k) (hμ : 0 < μ) (hμ' : μ ≤ 1) (hA : 0 ≤ A)
    (h : ∀ s ∈ Icc 0 τ, HamiltonianAt T a H (matter s) q p s)
    (hr : ∀ s ∈ Icc 0 τ, ∀ b, Regular H (q s b))
    (hm : ∀ s ∈ Icc 0 τ, ∀ b, DifferentiableAt ℝ (matter s b) (q s b))
    (ha : ∀ s ∈ Icc 0 τ, ∀ b i, DifferentiableAt ℝ (L.A i) (q s b))
    (halg : ∀ s ∈ Icc 0 τ, ∀ b, Match H L (q s b))
    (hv : ∀ s ∈ Icc 0 τ, ∀ k, EvolutionAt (fun u => ref u k)
      (rhs T a (cRef s) (βRef s) (ref s k) (source s k)) s)
    (hc : ∀ s ∈ Icc 0 τ, ∀ i j x, DifferentiableAt ℝ (L.c i j) (q s x))
    (hb : ∀ s ∈ Icc 0 τ, Bounds T a (metricField L (q s)) (metricRate T a H L q p s)
      (shiftField L (q s)) K)
    (hell : ∀ s ∈ Icc 0 τ, ∀ x (u : I → ℝ), μ * (∑ i, u i ^ 2) ≤
      ∑ i, ∑ j, L.c i j (q s x) * u i * u j)
    (hf : ∀ s ∈ Ico 0 τ,
      totalNormSq ω (jetForcing T a H L q p matter ref source cRef βRef s) ≤
        A * totalNormSq ω (jetError T a H L q p ref s) + ε ^ 2)
    (hs : t ∈ Icc 0 τ) :
    μ * totalNormSq ω (jetError T a H L q p ref t) + ε ^ 2 ≤
      (13 * K * totalNormSq ω (jetError T a H L q p ref 0) + ε ^ 2) *
        Real.exp (164 * K * ((1 + A) / μ) * t) := by
  have canon (s : ℝ) (hs : s ∈ Icc 0 τ) := canonical_of_variation T a H L
    (matter s) q p s (h s hs) (hr s hs) (hm s hs) (ha s hs) (halg s hs)
  apply weighted_trajectory_bound ω T a (fun s => metricField L (q s))
    (metricRate T a H L q p) (fun s => shiftField L (q s))
    (jetError T a H L q p ref) (jetForcing T a H L q p matter ref source cRef βRef)
    hω hμ hμ' hA hb _ _ hell hf hs
  · intro s hs i j x
    exact (hc s hs i j x).hasFDerivAt.comp_hasDerivAt s ((canon s hs).qrate x)
  · intro s hs k
    exact canonical_difference T a H L (matter s) q p s (EuclideanSpace.proj k)
      (fun u => ref u k) (cRef s) (βRef s) (source s k) ht (canon s hs) (hv s hs k)

end Interval

#print axioms hamiltonian_trajectory_bound
#print axioms canonical_of_variation
#print axioms hamiltonian_energy_bound
#print axioms canonical_evolution
#print axioms difference_evolution
#print axioms canonical_difference
#print axioms canonical_energy_bound
end Repair.JetVariation
