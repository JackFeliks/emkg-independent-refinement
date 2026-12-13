import TorusTotalBound
import TorusGrone
import TorusVelocity
import TorusODETube
import TorusBounds

/-! Eighth-order bootstrap. The sublevel test controls four pointwise
derivatives and hence controls the discrete velocity uniformly. This gives
the partial-solution hypothesis required by the two-sided tube argument. -/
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

def EnergyRate (K : Set E) (H : E → E → E → ℝ)
    (A : E → Axis → E → E) (g : E → E) : Prop :=
  ∀ (m : ℕ), 8 ≤ m → ∀ M : ℝ, 0 < M →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (u : ℝ → Grid n → E) (t : ℝ),
      Evolves n A g u t → (∀ x, u t x ∈ K) →
      (∀ w : List Axis, w.length ≤ m-4 → ∀ x, ‖jet n w (u t) x‖ ≤ M) →
      ∃ d : ℝ, HasDerivAt (fun s => total n H m (u s)) d t ∧ |d| ≤ C * total n H m (u t)

def EnergyBound (r : ℝ) (H : E → E → E → ℝ) (m : ℕ) (u : Family E) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ (n : ℕ) (t : ℝ), t ∈ Icc (-r) r → total n H m (u n t) ≤ B

def Centered (r : ℝ) (K : Set E) (A : E → Axis → E → E) (g : E → E)
    (d : Spatial → E) (u : Family E) : Prop :=
  ∀ n, ContDiff ℝ ∞ (u n) ∧ u n 0 = sample n d ∧
    (∀ t ∈ Icc (-r) r, Evolves n A g (u n) t) ∧
    (∀ t ∈ Icc (-r) r, ∀ x, u n t x ∈ K)

variable [FiniteDimensional ℝ E]

theorem startup_bound (P : Symmetrized Ω H A g)
    (hc : IsCompact K) (hi : K ⊆ Ω)
    (hd : ContDiff ℝ ∞ d) (hp : FieldPeriodic (fun z => d z.2)) (ha : ∀ x, d x ∈ K)
    (rate : EnergyRate K H A g) :
    ∃ (r B V : ℝ), 0 < r ∧ 0 < B ∧ 0 < V ∧
    ∀ (n : ℕ) (a b : ℝ), a ∈ Icc (-r) 0 → b ∈ Icc 0 r →
      ∀ u : ℝ → Grid n → E, u 0 = sample n d →
        (∀ t ∈ Icc a b, Evolves n A g u t) →
        (∀ t ∈ Icc a b, ∀ x, u t x ∈ K) →
        ∀ t ∈ Icc a b, total n H 8 (u t) ≤ B ∧ ∀ x, ‖rhs n A g (u t) x‖ ≤ V := by
  obtain ⟨B,hB,I⟩ := total_initial P hc hi hd hp ha 8
  have B2 : 0 < 2*B := by positivity
  obtain ⟨M,hM,L⟩ := total_pointwise P hc hi B2
  obtain ⟨C,hC,R⟩ := rate 8 le_rfl M hM
  obtain ⟨V,hV,S⟩ := velocity_bound P hc hi hM
  obtain ⟨r,hr,W⟩ := startup hB hC
  refine ⟨r,2*B,V,hr,B2,hV,?_⟩
  intro n a b a' b' u h0 eq safe
  have init : total n H 8 (u 0) ≤ B := by rw [h0]; exact I n
  have smooth : ContinuousOn (fun s => total n H 8 (u s)) (Icc a b) :=
    fun t h => (total_continuous P 8 (eq t h) (fun x => hi (safe t h x))).continuousWithinAt
  have bound := W a b a' b' _ smooth init (fun t h l =>
    R n u t (eq t h) (safe t h) (fun w hw => L n 8 (u t) (safe t h) l w (by omega)))
  intro t h
  exact ⟨bound t h,S n (u t) (safe t h)
    (fun i => L n 8 (u t) (safe t h) (bound t h) [i] (by simp))⟩

theorem centered_low (P : Symmetrized Ω H A g)
    (hd : ContDiff ℝ ∞ d) (hp : FieldPeriodic (fun z => d z.2)) (ha : ∀ x, d x ∈ Ω)
    (rate : ∀ K : Set E, IsCompact K → K ⊆ Ω → EnergyRate K H A g) :
    ∃ (r : ℝ) (K : Set E) (u : Family E), 0 < r ∧ IsCompact K ∧ K ⊆ Ω ∧
      (∀ x, d x ∈ K) ∧ Centered r K A g d u ∧ EnergyBound r H 8 u := by
  obtain ⟨D,hD,hi,start,L⟩ := ode_tube P hd.continuous hp ha
  obtain ⟨r,B,V,hr,hB,hV,W⟩ := startup_bound P hD hi hd hp start (rate D hD hi)
  obtain ⟨τ,hτ,u,Z⟩ := L r V hr hV (fun n a b a' b' v _ h0 eq safe t h =>
    (W n a b a' b' v h0 eq safe t h).2)
  refine ⟨τ,D,u,hτ.1,hD,hi,start,Z,B,hB,?_⟩
  intro n t h
  obtain ⟨_,h0,eq,safe⟩ := Z n
  exact (W n (-τ) τ ⟨neg_le_neg hτ.2,neg_nonpos.mpr hτ.1.le⟩ ⟨hτ.1.le,hτ.2⟩
    (u n) h0 eq safe t h).1

#print axioms centered_low
end EMKG.Full.Geometry.Charged.Jets.Torus
