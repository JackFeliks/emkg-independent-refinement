import ZeroInputs
import ZeroGrowth
import TimeJetInitial

/-! Initial analyticity alone supplies the growth criterion. No positive-time
equation or existence principle occurs among the inputs. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Set Filter Physical
open scoped ContDiff Topology
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 8192

set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 24576
variable {κ e μ : ℝ} {f b : Fields}

def AnalyticTrace (b : Fields) : Prop :=
  ∀ x ∈ cube, AnalyticAt ℝ (fun y : Spatial => fieldValue b (0,y)) x

theorem hamiltonian_estimate (hb : RegularFields b)
    (h : ∀ n : ℕ, Approx κ e μ b n f) (a : AnalyticTrace b) :
    InitialBound f := by
  let s := fun p : Prolonged => prolongRHS κ e μ (p,0)
  let M := prolong_linear κ e μ
  let u := prolong f
  have H := (h 0).regular
  have eq : qOperator s M u = fun z => prolongRHS κ e μ (u z,spatialD u z) :=
    funext fun z => (prolong_affine κ e μ (u z) (spatialD u z)).symm
  have hs : ContDiff ℝ ∞ (qOperator s M u) := by
    rw [eq]
    exact enlarged_rate_smooth κ e μ H
  have c : ∀ n, Contact n (dt u) (qOperator s M u) := by
    rw [eq]
    exact (prolong_all h).2.2
  have hu : ContDiff ℝ ∞ u := prolong_smooth H
  intro x hx
  have trace : AnalyticAt ℝ (fun y : Spatial => u (0,y)) x := by
    unfold u
    rw [prolong_trace hb h]
    exact prolong_slice_analytic hb (a x hx)
  have S : AnalyticAt ℝ s (u (0,x)) :=
    prolong_source_analytic (s:=u (0,x)) κ e μ (H.det (0,x)) (H.lapse (0,x))
  have L : AnalyticAt ℝ M (u (0,x)) :=
    prolong_linear_analytic (s:=u (0,x)) κ e μ (H.det (0,x)) (H.lapse (0,x))
  obtain ⟨δ,C,R,d,p,r,bnd⟩ := quasilinear_growth hu hs c trace S L
  exact ⟨δ,C,R,d,p,r,fun y hy n => (fst_bound hu n (0,y)).trans (bnd y hy n)⟩

theorem finite_of_trace (hb : RegularFields b) (h : ∀ n : ℕ, Approx κ e μ b n f)
    (a : AnalyticTrace b) : FiniteBound κ e μ b :=
  (initial_bound_iff_finite h).mp (hamiltonian_estimate hb h a)

theorem trace_of_germ (eq : SliceEq f b)
    (a : ∀ x ∈ cube, AnalyticAt ℝ (fieldValue f) (0,x)) : AnalyticTrace b := by
  intro x hx
  rw [← show (fun y : Spatial => fieldValue f (0,y)) = fun y : Spatial => fieldValue b (0,y)
      from funext eq]
  have L : ContDiffAt ℝ ω (fun y : Spatial => ((0:ℝ),y)) x := contDiffAt_const.prodMk contDiffAt_id
  exact AnalyticAt.comp (f:=fun y : Spatial => ((0:ℝ),y)) (a x hx) L.analyticAt

theorem analytic_hamiltonian_iff (κ e μ : ℝ) (b : Fields) (hb : RegularFields b)
    (hp : PeriodicFields b) (ha : ∀ x : Spatial, b.X (0,x) ∈ admissibleConfigs) :
    AnalyticTrace b ↔
      ∃ (g : Fields) (T : ℝ), 0 < T ∧ RegularFields g ∧ PeriodicFields g ∧ SliceEq g b ∧
        (∀ x ∈ cube, AnalyticAt ℝ (fieldValue g) (0,x)) ∧ VariationalLaw κ e μ T g := by
  constructor
  · intro a
    obtain ⟨f,h⟩ := all_orders κ e μ b hb hp ha
    exact (analytic_existence_iff κ e μ b hb hp ha).mp (finite_of_trace hb h a)
  · rintro ⟨g,_,_,_,_,eq,a,_⟩
    exact trace_of_germ eq a

theorem spatial_trace_limit (d : SpatialData) (hk : κ ≠ 0) (he : e≠0)
    (a : AnalyticTrace (d.fields κ e μ)) :
    ChargedSlice κ e μ d ∧ AnalyticLimit κ e μ (d.fields κ e μ) := by
  obtain ⟨H,_,h,_⟩ := spatial_all (μ:=μ) d hk he
  exact ⟨H,(spatial_criterion d hk he).2.mp (finite_of_trace (d.regular κ e μ) h a)⟩

theorem magnetic_trace_limit (d : MagneticData) (hk : κ ≠ 0) (he : e≠0)
    (a : AnalyticTrace (d.fields κ e μ)) :
    MagneticSlice d κ e μ ∧ AnalyticLimit κ e μ (d.fields κ e μ) := by
  obtain ⟨H,_,h,_⟩ := magnetic_all (μ:=μ) d hk he
  exact ⟨H,(magnetic_criterion d hk he).2.mp (finite_of_trace H.regular h a)⟩

theorem two_solutions :
    (ChargedSlice 1 2 1 sineData ∧ AnalyticLimit 1 2 1 (sineData.fields 1 2 1)) ∧
    (MagneticSlice magneticExample 1 2 1 ∧ AnalyticLimit 1 2 1 (magneticExample.fields 1 2 1)) :=
  ⟨spatial_trace_limit sineData (by norm_num) (by norm_num)
    (trace_of_germ (fun _ => rfl) (fun x _ => sine_analytic (0,x) (mem_univ _))),
   magnetic_trace_limit magneticExample (by norm_num) (by norm_num)
    (trace_of_germ (fun _ => rfl) (fun x _ => magnetic_analytic (0,x) (mem_univ _)))⟩

#print axioms analytic_hamiltonian_iff
#print axioms two_solutions
end EMKG.Full.Geometry.Charged.Jets
