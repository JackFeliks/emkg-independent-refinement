import GaugeEstimate

/-! Transfer from instantaneous zero-primary response identities on Gauss
slices to all initial orders, and to an interval for analytic germs.
The estimates apply along the original full Hamiltonian evolution. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical
open scoped Matrix ContDiff
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 24576

open Set Filter ConstraintContact
open scoped Topology
variable {κ e μ T : ℝ} {b f : Fields}

def BareClosed (κ e μ : ℝ) (f : Fields) : Prop :=
  ∀ t : ℝ, (∀ x, continuumGauss e f (t,x)=0) → ∀ s, ∀ S : Test s,
    normalRemainder κ e μ f S t = 0 ∧ ∀ i, tangentRemainder κ e μ f i S t = 0

def GapBound (f : Fields) (T : ℝ) (g : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, t ≤ 1 → (g t)^2 ≤ C * monitor f t

theorem Close.of_zero {g r : ℝ → ℝ} (h : Close f T g r) (Z : ∀ t ∈ Icc 0 T, r t = 0) :
    GapBound f T g := by
  obtain ⟨C,c,H⟩ := h
  exact ⟨C,c,fun t a b => by simpa only [Z t a,sub_zero] using H t a b⟩

theorem GapBound.controlled {g : ℝ → ℝ} (h : GapBound f T g) (ht : 0 < T) : Controlled f g := by
  obtain ⟨C,c,H⟩ := h
  refine ⟨C,c,Eventually.frequently ?_⟩
  filter_upwards [Ioc_mem_nhdsGT (lt_min ht one_pos)] with t u
  obtain ⟨tT,t1⟩ := le_min_iff.mp u.2
  rw [mul_pow]
  exact (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ u.1.le t1)).trans
    (H t ⟨u.1.le,tT⟩ t1)

theorem BareClosed.bounds (B : BareClosed κ e μ f)
    (hk : κ ≠ 0) (he : e ≠ 0) (hf : RegularFields f) (hp : PeriodicFields f)
    (law : VariationalLaw κ e μ T f) (G : ∀ x, continuumGauss e f (0,x)=0)
    (c : Coeff) {s : Scalar} (S : Test s) :
    GapBound f T (normalGap κ e μ f c (freezeTest s)) ∧
      ∀ i, GapBound f T (tangentGap κ e μ f i (freezeTest s)) := by
  have P (t : ℝ) (a : t ∈ Icc 0 T) :=
    B t (fun x => (instant_of_law he hf hp law G t a x).2) s S
  exact ⟨(normal_estimate hk hf hp law c S).of_zero (fun t a => (P t a).1),
    fun i => (tangent_estimate hk hf hp law i S).of_zero (fun t a => (P t a).2 i)⟩

theorem BareClosed.weak (B : BareClosed κ e μ f)
    (hk : κ ≠ 0) (he : e ≠ 0) (ht : 0 < T) (hf : RegularFields f) (hp : PeriodicFields f)
    (law : VariationalLaw κ e μ T f) (G : ∀ x, continuumGauss e f (0,x)=0)
    (c : Coeff) : WeakEstimate κ e μ f c := by
  intro s S
  obtain ⟨N,Mw⟩ := B.bounds hk he hf hp law G c S
  exact ⟨N.controlled ht,fun i => (Mw i).controlled ht⟩

theorem BareClosed.jets (B : BareClosed κ e μ f)
    (hk : κ ≠ 0) (he : e ≠ 0) (ht : 0 < T) (hf : RegularFields f) (hp : PeriodicFields f)
    (law : VariationalLaw κ e μ T f) (G : ∀ x, continuumGauss e f (0,x)=0)
    (init : ∀ x, gravityZero κ e μ f (0,x) ∧ primaryZero f (0,x)) :
    GravityJets κ e μ f ∧ ∀ n, PrimaryFlat f n :=
  (B.weak hk he ht hf hp law G (realizedCoefficients e μ f 0)).jets
    hk he ht hf hp law G init

theorem BareClosed.propagate (B : BareClosed κ e μ f)
    (hk : κ ≠ 0) (he : e ≠ 0) (ht : 0 < T) (hf : RegularFields f) (hp : PeriodicFields f)
    (law : VariationalLaw κ e μ T f) (G : ∀ x, continuumGauss e f (0,x)=0)
    (init : ∀ x, gravityZero κ e μ f (0,x) ∧ primaryZero f (0,x))
    (A : ∀ x ∈ cube, AnalyticAt ℝ (fieldValue f) (0,x)) :
    ∃ τ ∈ Ioc 0 T, ConstraintsOn κ e μ τ f :=
  (primary_iff hk he ht hf hp law G A).mp (B.jets hk he ht hf hp law G init).2

theorem of_closed (h : Result b f T) (B : BareClosed 1 2 1 f) :
    GravityJets 1 2 1 f ∧ (∀ n, iteratedDeriv (2*n) (monitor f) 0 = 0) ∧
      ∃ τ ∈ Ioc 0 T, ConstraintsOn 1 2 1 τ f ∧ ChargedEndpoint b f τ ∧
        ProjectedLimit 1 2 1 τ b f := by
  have E := h.endpoint
  exact (h.criterion (realizedCoefficients 2 1 f 0)).mp
    (B.weak one_ne_zero (show (2:ℝ) ≠ 0 by norm_num) E.ht E.hf E.hp E.law E.G (realizedCoefficients 2 1 f 0))

#print axioms BareClosed.bounds
#print axioms BareClosed.weak
#print axioms BareClosed.jets
#print axioms BareClosed.propagate
#print axioms of_closed
end EMKG.Full.Geometry.Charged.Jets.ADM
