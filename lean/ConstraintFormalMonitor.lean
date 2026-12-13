import ConstraintEven
import ConstraintPrimaryIff

/-! A scalar criterion computed entirely on the smooth formal representative.
Only the actual variational development needs analyticity near the trace. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Set Physical
open scoped ContDiff
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {κ e μ T : ℝ} {f g b : Fields} {n : ℕ}

theorem primary_contact_iff (hf : RegularFields f) (hg : RegularFields g)
    (h : Contact n (fieldValue f) (fieldValue g)) : PrimaryFlat g n ↔ PrimaryFlat f n := by
  have P : Contact n (πN f) (πN g) :=
    h.comp (field_smooth hf) (field_smooth hg) (F:=fun y => N y.1.2)
      (fun _ => cd_N contDiffAt_id.fst.snd) (fun _ => cd_N contDiffAt_id.fst.snd)
  have S (i : Axis) : Contact n (πB f i) (πB g i) :=
    h.comp (field_smooth hf) (field_smooth hg) (F:=fun y => shift y.1.2 i)
      (fun _ => cd_shift contDiffAt_id.fst.snd i) (fun _ => cd_shift contDiffAt_id.fst.snd i)
  constructor
  · intro G
    exact ⟨fun k hk x => (P k hk x).trans (G.1 k hk x),
      fun i k hk x => (S i k hk x).trans (G.2 i k hk x)⟩
  · intro F
    exact ⟨fun k hk x => (P k hk x).symm.trans (F.1 k hk x),
      fun i k hk x => (S i k hk x).symm.trans (F.2 i k hk x)⟩

theorem formal_monitor_iff (hk : κ ≠ 0) (he : e ≠ 0) (ht : 0 < T)
    (hf : RegularFields f) (hp : PeriodicFields f) (law : VariationalLaw κ e μ T f)
    (G : ∀ x, continuumGauss e f (0,x)=0) (eq : SliceEq f b)
    (A : ∀ x ∈ cube, AnalyticAt ℝ (fieldValue f) (0,x))
    (p : ∀ n : ℕ, Approx κ e μ b n g) :
    (∀ n, iteratedDeriv (2*n) (monitor g) 0 = 0) ↔
      ∃ τ ∈ Ioc 0 T, ConstraintsOn κ e μ τ f := by
  rw [even_iff (p 0).regular (p 0).periodic,← primary_iff hk he ht hf hp law G A]
  exact forall_congr' fun k => primary_contact_iff hf (p 0).regular
    (necessary_all ht hf hp law eq p k).1.down

/-- Choose one smooth representative from the initial data alone. The same
sequence of scalar tests applies to every admissible analytic development. -/
theorem borel_monitor (κ e μ : ℝ) (hk : κ ≠ 0) (he : e ≠ 0) (b : Fields)
    (hb : RegularFields b) (pb : PeriodicFields b)
    (ha : ∀ x : Spatial, b.X (0,x) ∈ admissibleConfigs) :
    ∃ g : Fields, (∀ n : ℕ, Approx κ e μ b n g) ∧
      ∀ (f : Fields) (T : ℝ), 0 < T → RegularFields f → PeriodicFields f →
        VariationalLaw κ e μ T f → (∀ x, continuumGauss e f (0,x)=0) → SliceEq f b →
        (∀ x ∈ cube, AnalyticAt ℝ (fieldValue f) (0,x)) →
        ((∀ n, iteratedDeriv (2*n) (monitor g) 0 = 0) ↔
          ∃ τ ∈ Ioc 0 T, ConstraintsOn κ e μ τ f) := by
  obtain ⟨g,p⟩ := all_orders κ e μ b hb pb ha
  exact ⟨g,p,fun _ _ ht hf hp law G eq A => formal_monitor_iff hk he ht hf hp law G eq A p⟩

#print axioms formal_monitor_iff
#print axioms borel_monitor
end EMKG.Full.Geometry.Charged.Jets.ADM
