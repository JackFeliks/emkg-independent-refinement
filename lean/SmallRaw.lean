import StageCap

/-! Reconstruction of the common near-flat chart from the ten physical
configuration coordinates. The small radius controls the values. The
slope for differences follows from the state family estimate. -/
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

def gravitySpectrum (center : V) (u : Spatial → State) (d : Freq) : Raw :=
  fun i => sourceCoeff (fun x => (rebuild (u x)).1.1 i - center i) d

def gravityCoordinate (i : Fin 10) : State →ₗ[ℝ] ℝ where
  toFun z := (rebuild z).1.1 i
  map_add' u v := by rw [map_add]; rfl
  map_smul' c u := by rw [map_smul]; rfl

theorem raw_cap {a : Freq → Raw} {B : Fin 10 → ℝ}
    (h : ∀ i, Cap s (fun d => a d i) (B i)) :
    Cap s a (∑ i, B i) := by
  let v : Freq → Fibre (Fin 10) := fun d => WithLp.toLp 2 (a d)
  have f : Cap s v (∑ i, B i) := fibre_cap h
  refine ⟨f.1,fun Ω => le_trans ?_ (f.2 Ω)⟩
  refine Finset.sum_le_sum fun d _ => pow_le_pow_left₀
    (mul_nonneg (wt_pos s d).le (norm_nonneg _)) ?_ 2
  exact mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg (norm_nonneg (v d))).mpr
    fun i => PiLp.norm_apply_le (v d) i) (wt_pos s d).le

theorem small_raw {ι : Type} {δ : ι → ι → ℝ} {w : ι → Spatial → State} {C r : ℝ}
    (h : Variation.VC s δ w) (hs : 4 ≤ s) (mom : Moment C) (hc : 0 ≤ C)
    (center : V) (flat : q center = 1) (unit : N center = 1) (hr : 0 ≤ r)
    (tiny : gain C s * (6*tripleR (gain C s) r) < 1/2)
    (size : ∀ t, Cap s (gravitySpectrum center (w t)) r) :
    ∃ D, Nonempty (GravityRaw s δ (fun t x => (rebuild (w t x)).1.1) C r D) := by
  have cfg (i : Fin 10) : Controlled s δ (fun t x => (rebuild (w t x)).1.1 i - center i) :=
    (h (gravityCoordinate i)).sub (.const (center i)) hs
  choose B E hb he bd dh ev using fun i => scalar_source hs (cfg i)
  refine ⟨∑ i, E i,⟨⟨center,flat,unit,(fun t => gravitySpectrum center (w t)),?_,
    mom,hc,hs,hr,Finset.sum_nonneg fun i _ => he i,size,?_,tiny⟩⟩⟩
  · intro t x i
    let L : Raw →L[ℂ] ℂ := ContinuousLinearMap.proj i
    have eq : synth (gravitySpectrum center (w t)) x i =
        synth (fun d => gravitySpectrum center (w t) d i) x := by
      change L (synth (gravitySpectrum center (w t)) x) = _
      unfold synth
      rw [L.map_tsum ((size t).absolute mom hs x).1.of_norm]
      rfl
    rw [eq]
    simp only [gravitySpectrum,ev i t x,Complex.ofReal_sub,add_sub_cancel]
  · intro t u
    rw [Finset.sum_mul]
    exact raw_cap (B:=fun i => E i * δ t u) fun i => dh i t u

#print axioms raw_cap
#print axioms small_raw
end EMKG.Uniform.Torus.Family
