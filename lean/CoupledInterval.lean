import Antisymmetric
import CoupledRate
import ReferenceData
import TubeBootstrap

/-! Coupled interval estimate and the reference-only first-exit criterion.
The first-exit proof removes the future numerical tube hypothesis. -/
noncomputable section
namespace EMKG.Full
open scoped Real
open Set Relative Repair.JetVariation
open Repair.Midpoint.Gauge (Shifts)
open Physical (coeff wave q)
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 100000

theorem lower_timelike (U : Region) (e μ : ℝ)
    (hp : ∀ X ∈ U.chart, (q X).PosDef) (ht : ∀ X ∈ U.chart, Timelike X) :
    LowerMatter U e μ := by
  apply lower_of_principal
  · intro G _ T h x y
    have H := skew_observation T h x y
    exact Prod.ext (funext fun i => funext (H.1 i)) (funext fun i => funext (H.2 i))
  · intro j hj w hi hm hw
    have hj' : j.2.1.1 ∈ U.chart := ⟨j,hj,rfl⟩
    have hsk : Skew w :=
      ⟨fun i j => congrFun (congrFun (congrArg Prod.fst hm) i) j,
       fun i j => congrFun (congrFun (congrArg Prod.snd hm) i) j⟩
    exact principal_skew e μ j w (hp _ hj') (U.hs _ hj).2 (ht _ hj') hi hsk hw

theorem Consistent.diff {G : Type} [Fintype G] {T : Shifts G} {h κ e μ : ℝ}
    {v : ℝ → Phase G} {L M t : ℝ} (H : Consistent T h κ e μ v L M t) :
    DifferentiableAt ℝ v t := by
  obtain ⟨_,_,_,hd,_⟩ := H
  exact hd.differentiableAt

theorem coupled_interval (U : Region) (κ e μ L : ℝ)
    (hp : ∀ X ∈ U.chart, (q X).PosDef) (ht : ∀ X ∈ U.chart, Timelike X)
    (symbols : ∀ X ∈ U.chart, Match (coeff κ) (wave κ) X) :
    ∃ η c B D : ℝ, 0 < η ∧ 0 < c ∧ 0 ≤ B ∧ 0 ≤ D ∧
      ∀ {G : Type} [Fintype G] (T : Shifts G) (h : ℝ) (u v : ℝ → Phase G) (τ M t : ℝ),
      |h| ≤ η → h ≠ 0 → e ≠ 0 → Commuting T →
      (∀ s ∈ Icc 0 τ, OnShell T h κ e μ u s) →
      (∀ s ∈ Icc 0 τ, Inside T h U (u s)) → (∀ s ∈ Icc 0 τ, Inside T h U (v s)) →
      (∀ s ∈ Icc 0 τ, Consistent T h κ e μ v L M s) → t ∈ Icc 0 τ →
      c * defectSq T h (u t-v t) + c*M ≤
        (B * defectSq T h (u 0-v 0) + c*M) * Real.exp (D/c*t) := by
  obtain ⟨η,c,B,K,W,hη,hc,hB,hK,hW,eqv⟩ :=
    coupled_equivalence U κ e μ hp symbols (lower_timelike U e μ hp ht)
  obtain ⟨D,hD,rate⟩ := coupled_differential U κ e μ L K W hK hW hp symbols
  refine ⟨η,c,B,D,hη,hc,hB,hD,?_⟩
  intro G _ T h u v τ M t small hh he comm dyn hu hv ref hs
  obtain ⟨g,r,data⟩ := reference_data T h κ U v L τ (fun s h => (ref s h).diff)
    hv (fun s h => (ref s h).1)
  apply driven_bound (coupled T h κ e μ u v K W) (fun s => defectSq T h (u s-v s))
    M c B D τ t hc hD _ hs
  intro s hτ
  obtain ⟨lo,hi⟩ := eqv T h u v s small (hu s hτ) (hv s hτ)
  exact ⟨lo,hi,rate T h u v g r M s hh he comm
    ⟨dyn s hτ,hu s hτ,hv s hτ,(data s hτ).1,(data s hτ).2⟩ (ref s hτ)⟩

private theorem scale_mean {c B D n A P h t τ F F₀ : ℝ}
    (hc : 0 < c) (hb : 0 ≤ B) (hd : 0 ≤ D) (hn : 0 < n) (ha : 0 ≤ A) (hp : 0 ≤ P)
    (ht : t ≤ τ) (hi : F₀ / n ≤ A * h^4)
    (he : c*F + c*(P*h^4*n) ≤ (B*F₀+c*(P*h^4*n))*Real.exp (D/c*t)) :
    √(F/n) ≤ √((B*A+c*P)/c*Real.exp (D/c*τ)) * h^2 := by
  have H := mul_le_mul_of_nonneg_left ((div_le_iff₀ hn).mp hi) hb
  have hi' : B*F₀+c*(P*h^4*n) ≤ (B*A+c*P)*h^4*n := by linarith only [H]
  have hx := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht (div_nonneg hd hc.le))
  have hy := he.trans (mul_le_mul hi' hx (Real.exp_pos _).le (by positivity))
  have hs : F/n ≤ (B*A+c*P)/c*Real.exp (D/c*τ)*(h^2)^2 := by
    rw [div_le_iff₀ hn, div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
      le_div_iff₀ hc]
    linarith only [hy, show 0 ≤ c*(P*h^4*n) by positivity]
  simpa only [Real.sqrt_mul (by positivity : 0 ≤ (B*A+c*P)/c*Real.exp (D/c*τ)),
    Real.sqrt_sq (sq_nonneg h)] using Real.sqrt_le_sqrt hs

variable {G : Type} [Fintype G] (T : Shifts G) (h : ℝ) (U : Region) (v : ℝ → Phase G)

def Buffer (δ τ : ℝ) : Prop :=
  ∀ s ∈ Icc 0 τ, ∀ x, ∀ z : Jet, ‖z - slots (base h) (J T h) (v s) x‖ ≤ δ → z ∈ U.S

theorem Buffer.inside {δ τ : ℝ} (hb : Buffer T h U v δ τ) (hδ : 0 < δ) :
    ∀ s ∈ Icc 0 τ, Inside T h U (v s) := by
  intro s hs x
  exact hb s hs x _ (by rw [sub_self, norm_zero]; exact hδ.le)

/-- The input budget involves only the initial state and reference.
The population bound is appropriate to a bounded three-dimensional volume. -/
structure Prepared (κ e μ L τ A P δ V₀ : ℝ) (y : Phase G) : Prop where
  commute : Commuting T
  volume : (Fintype.card G : ℝ) * h^3 ≤ V₀
  buffer : Buffer T h U v δ τ
  initial : defectSq T h (y-v 0) / Fintype.card G ≤ A*h^4
  source : ∀ s ∈ Icc 0 τ, Consistent T h κ e μ v L (P*h^4*Fintype.card G) s

/-- Prefix estimate and first exit. A candidate may follow an arbitrary
continuous extension outside the admissible region. It never uses it. -/
theorem coupled_bootstrap (U : Region) (κ e μ L τ A P δ V₀ : ℝ)
    (he : e ≠ 0) (hA : 0 ≤ A) (hP : 0 ≤ P) (hδ : 0 < δ) (hV : 0 < V₀)
    (hp : ∀ X ∈ U.chart, (q X).PosDef) (ht : ∀ X ∈ U.chart, Timelike X)
    (symbols : ∀ X ∈ U.chart, Match (coeff κ) (wave κ) X) :
    ∃ η C : ℝ, 0 < η ∧ 0 ≤ C ∧ ∀ {G : Type} [Fintype G] [Nonempty G]
      (T : Shifts G) (h : ℝ) (v u : ℝ → Phase G), 0 < h → h < η →
      Prepared T h U v κ e μ L τ A P δ V₀ (u 0) →
      ContinuousOn u (Icc 0 τ) →
      (∀ s ∈ Icc 0 τ, Inside T h U (u s) → OnShell T h κ e μ u s) →
      ∀ t ∈ Icc 0 τ, Inside T h U (u t) ∧
        √(defectSq T h (u t-v t)/Fintype.card G) ≤ C*h^2 := by
  obtain ⟨η,c,B,D,hη,hc,hB,hD,interval⟩ := coupled_interval U κ e μ L hp ht symbols
  let C := √A + √((B*A+c*P)/c*Real.exp (D/c*τ))
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨min η (δ^2 / ((C^2+1)*V₀)), C, lt_min hη (by positivity), hC, ?_⟩
  intro G _ _ T h v u hh small data hu law
  obtain ⟨s₁,s₂⟩ := lt_min_iff.mp small
  have hn : (0 : ℝ) < Fintype.card G := by positivity
  have hv : ContinuousOn v (Icc 0 τ) :=
    fun s hs => (data.source s hs).diff.continuousAt.continuousWithinAt
  have vi := Buffer.inside T h U v data.buffer hδ
  apply tube_bootstrap_mean T h U u v τ δ C hδ hu hv data.buffer
    (three_dimensional_threshold _ C h δ V₀ hh.le hV data.volume s₂)
  · refine (Real.sqrt_le_sqrt data.initial).trans ?_
    rw [show h^4 = (h^2)^2 by ring, Real.sqrt_mul hA, Real.sqrt_sq (sq_nonneg h)]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Real.sqrt_nonneg _)) (sq_nonneg _)
  · intro t hτ inside
    have sub : Icc 0 t ⊆ Icc (0:ℝ) τ := Icc_subset_Icc_right hτ.2
    have H := interval T h u v t (P*h^4*Fintype.card G) t (by rw [abs_of_pos hh]; exact s₁.le)
      hh.ne' he data.commute (fun s hs => law s (sub hs) (inside s hs)) inside
      (fun s hs => vi s (sub hs)) (fun s hs => data.source s (sub hs)) ⟨hτ.1,le_rfl⟩
    exact (scale_mean hc hB hD hn hA hP hτ.2 data.initial H).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Real.sqrt_nonneg _)) (sq_nonneg _))

#print axioms lower_timelike
#print axioms coupled_interval
#print axioms coupled_bootstrap
end EMKG.Full

