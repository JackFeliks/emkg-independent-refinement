import VariationDensity
import GravityControl
import GravityEquationFields

/-! Uniform estimates for the true derivatives of the full density. -/
noncomputable section
namespace EMKG.Uniform.Variation
open Full Physical Relative Full.MatterSymbol Series Repair.Midpoint Repair.Midpoint.Gauge
open scoped ContDiff Topology
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192
variable {ι : Type} {δ : ι → ι → ℝ} {s : ℕ} {j : ι → Spatial → OJet}

open Full.GravityEquation
variable {κ e μ : ℝ}

theorem coefficients (κ e μ : ℝ) (hs : 4 ≤ s) (a : JetFamily s δ j)
    (b : MetricFamily s δ j) (r : ∀ t x, regular (j t x)) :
    (∀ dirs, Bound s δ j (iter (continuumDensity κ e μ) dirs)) ∧
    (∀ v, Controlled s δ (fun t x => grad (continuumDensity κ e μ) (j t x) v)) ∧
    (∀ u v, Controlled s δ (fun t x => hess (continuumDensity κ e μ) (j t x) u v)) := by
  have g := generate κ e μ hs a b
  have d := smooth_density κ e μ
  exact ⟨fun l => (g.iterated d l).bound hs r,fun v => (g.variation d v).bound hs r,
    fun u v => (g.second d u v).bound hs r⟩

theorem all_orders (κ e μ : ℝ) {z : ι → Freq → Raw} {C r D : ℝ}
    (m : Moment C) (hc : 0 ≤ C) (hs : 4 ≤ s) (hr : 0 ≤ r) (hd : 0 ≤ D)
    (a : JetFamily s δ j) (ex : ∀ t, RawRep (fun x => (j t x).1.1) (z t))
    (h : ∀ t, Cap s (z t) r) (dh : ∀ t u, Cap s (z t-z u) (D*δ t u))
    (tiny : gain C s*(6*tripleR (gain C s) r) < 1/2)
    (reg : ∀ t x, regular (j t x)) (dirs : List OJet) :
    Controlled s δ (fun t x => iter (continuumDensity κ e μ) dirs (j t x)) :=
  (coefficients κ e μ hs a (metric_from_slots m hc hs hr hd ex h dh tiny) reg).1 dirs

theorem mixed_configuration (κ e μ : ℝ) (hs : 4 ≤ s) (a : JetFamily s δ j)
    (b : MetricFamily s δ j) (r : ∀ t x, regular (j t x)) {U : ι → Spatial → V}
    (h : GVector s δ U) (v : OJet) :
    Controlled s δ (fun t x => hess (continuumDensity κ e μ) (j t x) (onlyX (U t x)) v) := by
  let L : V →ₗ[ℝ] OJet := {
    toFun := onlyX
    map_add' := by intros; simp [onlyX,Prod.mk_add_mk]
    map_smul' := by intros; simp [onlyX,Prod.smul_mk] }
  have eq (w : V) : onlyX w = ∑ i, w i • onlyX (EuclideanSpace.single i 1) := by
    have d : w = ∑ i, w i • (EuclideanSpace.single i (1:ℝ)) := by
      apply ext_inner_right ℝ
      intro z
      simp only [sum_inner,real_inner_smul_left,EuclideanSpace.inner_single_left,conj_trivial,
        one_mul]
      simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial,mul_comm]
    have p := congrArg L d
    rw [map_sum] at p
    simp only [map_smul] at p
    exact p
  simp_rw [eq (U _ _), map_sum,map_smul]
  simp
  exact .sum (fun i => (h i).mul ((coefficients κ e μ hs a b r).2.2 _ v) hs) hs

theorem gravity_source (κ e μ : ℝ) (hs : 4 ≤ s) (a : JetFamily s δ j)
    (b : MetricFamily s δ j) (r : ∀ t x, regular (j t x)) :
    GInput s δ (fun t x => source κ e μ (j t x)) := by
  have hy (i) : GVector s δ (fun t x => (j t x).1.2.2.1 i) := a.gradient i
  constructor
  · apply GVector.of_test
    intro v
    simp only [source_P]
    have neg := (Controlled.const (-1)).mul ((coefficients κ e μ hs a b r).2.1 (onlyX v)) hs
    simp only [neg_one_mul] at neg
    exact neg.add
      (.sum (fun i => mixed_configuration κ e μ hs a b r (hy i) (onlyY i v)) hs) hs
  · intro i
    apply GVector.of_test
    intro v
    simp only [source_Y]
    exact mixed_configuration κ e μ hs a b r (hy i) (onlyP v)

#print axioms coefficients
#print axioms all_orders
#print axioms mixed_configuration
#print axioms gravity_source
end EMKG.Uniform.Variation
