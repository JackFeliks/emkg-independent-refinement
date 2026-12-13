import SmallRaw

/-! A cutoff-independent neighborhood of every trial with a strict
spectral margin. The Lipschitz constant is obtained on the whole norm
ball before imposing any smallness condition on the metric spectrum. -/
noncomputable section
namespace EMKG.Uniform.Torus.Family
open Projection MeasureTheory UnitAddTorus Full Full.CoupledSymbol Series TimeRef
open scoped ENNReal Real ContDiff
set_option maxHeartbeats 6200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
variable {α : Type} [Fintype α] {n s : ℕ}
open Physical (q N V)
open GravityEquation (rebuild)
variable {C r R B : ℝ}

def safeSet (b : Module.Basis α ℝ State) (s : ℕ) (center : V) (R B : ℝ) : Sets α :=
  fun n => {z : SpaceN α n | ‖z‖ ≤ B+1 ∧ Cap s (gravitySpectrum center (poly b s z)) R}

theorem bounded_poly_vc (b : Module.Basis α ℝ State) (s : ℕ) (hs : 4 ≤ s)
    (D : Sets α) (hB : 0 ≤ B) (bound : ∀ n z, z ∈ D n → ‖z‖ ≤ B) :
    Variation.VC s (gap D) (fun t => poly b s (atIndex D t)) := by
  have jet := trial_control (N₀:=fun t : Index D => t.1) (atIndex D) b hs hB
    (fun t => bound _ _ t.2.property)
  have he := jet.map GravityEquation.extract.toLinearMap
  simp only [ContinuousLinearMap.coe_coe,trial_extract] at he
  exact he

theorem gravity_ball_bound (b : Module.Basis α ℝ State) (s : ℕ) (hs : 4 ≤ s)
    (center : V) (hB : 0 ≤ B) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (n : ℕ) (z y : SpaceN α n), ‖z‖ ≤ B → ‖y‖ ≤ B →
      Cap s (gravitySpectrum center (poly b s z) - gravitySpectrum center (poly b s y))
        (L * ‖z-y‖) := by
  let D : Sets α := fun n => {z : SpaceN α n | ‖z‖ ≤ B}
  let w := fun t => poly b s (atIndex D t)
  have h : Variation.VC s (gap D) w :=
    bounded_poly_vc b s hs D hB (fun _ _ hz => hz)
  have cfg (i : Fin 10) : Controlled s (gap D)
      (fun t x => (rebuild (w t x)).1.1 i - center i) :=
    (h (gravityCoordinate i)).sub (.const (center i)) hs
  choose A E ha he bd dh ev using fun i => scalar_source hs (cfg i)
  have hl := Finset.sum_nonneg (s:=Finset.univ) fun i _ => he i
  refine ⟨∑ i, E i,hl,fun n z y hz hy => ?_⟩
  have a : z ∈ D n := hz
  have c : y ∈ D n := hy
  refine Cap.mono ?_ (mul_le_mul_of_nonneg_left (gap_le a c) hl)
  rw [Finset.sum_mul]
  exact raw_cap (B:=fun i => E i * gap D (ix z a) (ix y c)) fun i => dh i (ix z a) (ix y c)

theorem safeSet_domain (b : Module.Basis α ℝ State) (s : ℕ) (hs : 4 ≤ s)
    (mom : Moment C) (hc : 0 ≤ C) (center : V) (flat : q center = 1) (unit : N center = 1)
    (hR : 0 ≤ R) (tiny : gain C s * (6*tripleR (gain C s) R) < 1/2) (hB : 0 ≤ B) :
    Nonempty (Domain (safeSet b s center R B) b s C) := by
  let D := safeSet b s center R B
  have pos : 0 ≤ B+1 := by positivity
  have bound : ∀ n z, z ∈ D n → ‖z‖ ≤ B+1 := fun _ _ hz => hz.1
  have h := bounded_poly_vc b s hs D pos bound
  obtain ⟨L,⟨raw⟩⟩ := small_raw h hs mom hc center flat unit hR tiny
    (fun t => t.2.property.2)
  exact ⟨⟨B+1,pos,bound,R,L,raw⟩⟩

theorem safeDomain (b : Module.Basis α ℝ State) (s : ℕ) (hs : 4 ≤ s)
    (mom : Moment C) (hc : 0 ≤ C) (center : V) (flat : q center = 1) (unit : N center = 1)
    (hr : 0 ≤ r) (lt : r < R) (tiny : gain C s * (6*tripleR (gain C s) R) < 1/2)
    (hB : 0 ≤ B) :
    ∃ (D : Sets α) (_d : Domain D b s C) (a : ℝ), 0 < a ∧
      (∀ n z, z ∈ D n → ‖z‖ ≤ B+1 ∧ Cap s (gravitySpectrum center (poly b s z)) R) ∧
      ∀ n : ℕ, ∀ z : SpaceN α n, ‖z‖ ≤ B →
        Cap s (gravitySpectrum center (poly b s z)) r →
        ∀ v, ‖v‖ ≤ a → z+v ∈ D n := by
  obtain ⟨d⟩ := safeSet_domain b s hs mom hc center flat unit (hr.trans lt.le) tiny hB
  obtain ⟨L,hL,lip⟩ := gravity_ball_bound b s hs center (by positivity : 0 ≤ B+1)
  have margin : 0 < R-r := sub_pos.mpr lt
  refine ⟨safeSet b s center R B,d,min 1 ((R-r)/(L+1)),by positivity,
    fun _ _ h => h,fun n z hz cap v hv => ?_⟩
  obtain ⟨hv1,hv2⟩ := le_min_iff.mp hv
  have bound := (norm_add_le z v).trans (add_le_add hz hv1)
  have small : L * ‖v‖ ≤ R-r := by
    have e := (le_div_iff₀ (by positivity : 0 < L+1)).mp hv2
    nlinarith [norm_nonneg v]
  have change := lip n (z+v) z bound (by linarith)
  rw [add_sub_cancel_left] at change
  have sum := change.add cap
  rw [sub_add_cancel] at sum
  exact ⟨bound,sum.mono (by linarith)⟩

#print axioms bounded_poly_vc
#print axioms gravity_ball_bound
#print axioms safeSet_domain
#print axioms safeDomain
end EMKG.Uniform.Torus.Family
