import TimeJetMixed
import TimeJetAnalyticBound
import TimeJetFormal
import TimeJetNecessary

/-! Any actual development analytic at the initial torus bounds all
prescribed mixed derivatives. The constants are independent of the order
and of which finite-order representative realizes that coefficient. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open scoped ContDiff
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 170000

def InitialBound (f : Fields) : Prop :=
  ∀ x ∈ cube, ∃ δ C R : ℝ, 0 < δ ∧ 0 < C ∧ 0 < R ∧
    ∀ y : Spatial, ‖y-x‖ < δ → ∀ n : ℕ,
      ‖iteratedFDeriv ℝ n (fieldValue f) (0,y)‖ ≤ C*R^n*(n.factorial:ℝ)

def FiniteBound (κ e μ : ℝ) (b : Fields) : Prop :=
  ∀ x ∈ cube, ∃ δ C R : ℝ, 0 < δ ∧ 0 < C ∧ 0 < R ∧
    ∀ y : Spatial, ‖y-x‖ < δ → ∀ n : ℕ, ∀ g : Fields, Approx κ e μ b n g →
      ‖iteratedFDeriv ℝ n (fieldValue g) (0,y)‖ ≤ C*R^n*(n.factorial:ℝ)

variable {κ e μ T : ℝ} {b f g : Fields}

theorem finite_derivative_unique {n : ℕ} (p : Approx κ e μ b n f)
    (q : Approx κ e μ b n g) (y : Spatial) :
    iteratedFDeriv ℝ n (fieldValue f) (0,y) = iteratedFDeriv ℝ n (fieldValue g) (0,y) :=
  full_contact_finite (field_smooth p.regular) (field_smooth q.regular)
    (formal_unique p.regular q.regular (fun z => (p.initial z).trans (q.initial z).symm)
      p.solves q.solves) y

theorem initial_bound_iff_finite (h : ∀ n, Approx κ e μ b n f) :
    InitialBound f ↔ FiniteBound κ e μ b := by
  constructor
  · intro H x hx
    obtain ⟨δ,C,R,d,c,r,K⟩ := H x hx
    refine ⟨δ,C,R,d,c,r,?_⟩
    intro y hy n g p
    rw [finite_derivative_unique p (h n) y]
    exact K y hy n
  · intro H x hx
    obtain ⟨δ,C,R,d,c,r,K⟩ := H x hx
    exact ⟨δ,C,R,d,c,r,fun y hy n => K y hy n f (h n)⟩

theorem necessary_finite_bound (hT : 0 < T) (hg : RegularFields g) (pg : PeriodicFields g)
    (eq : SliceEq g b) (law : VariationalLaw κ e μ T g)
    (ha : ∀ x ∈ cube, AnalyticAt ℝ (fieldValue g) (0,x)) :
    FiniteBound κ e μ b := by
  intro x hx
  obtain ⟨δ,C,R,d,c,r,K⟩ := analytic_bound (ha x hx)
  refine ⟨δ,C,R,d,c,r,?_⟩
  intro y hy n f p
  have E := full_contact_finite (field_smooth hg) (field_smooth p.regular)
    (p.necessary_contact hT hg pg law eq) y
  rw [← E]
  apply K
  simpa only [Prod.mk_sub_mk,sub_self,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)] using hy

theorem necessary_bound (h : ∀ n, Approx κ e μ b n f) (hT : 0 < T)
    (hg : RegularFields g) (pg : PeriodicFields g) (eq : SliceEq g b)
    (law : VariationalLaw κ e μ T g)
    (ha : ∀ x ∈ cube, AnalyticAt ℝ (fieldValue g) (0,x)) :
    InitialBound f :=
  (initial_bound_iff_finite h).mpr (necessary_finite_bound hT hg pg eq law ha)

#print axioms initial_bound_iff_finite
#print axioms necessary_finite_bound
#print axioms necessary_bound
end EMKG.Full.Geometry.Charged.Jets
