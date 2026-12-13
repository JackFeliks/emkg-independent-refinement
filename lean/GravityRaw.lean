import GravityRecoveryControl

/-! A common near-identity Fourier budget for all ten configuration
slots. The lapse is included in the synthesis, in addition to the six
metric coordinates needed by RawRep. -/
noncomputable section
namespace EMKG.Uniform.Series
open Full Physical Full.GravitySymbol
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

variable {ι : Type} {δ : ι → ι → ℝ} {s : ℕ} {X U W : ι → Spatial → V}
  {a b : ι → Spatial → Input} {j : ι → Spatial → OJet}

variable {C r D₀ : ℝ} {z : Freq → Raw}

structure GravityRaw (s : ℕ) {ι : Type} (δ : ι → ι → ℝ) (X : ι → Spatial → V)
    (C r D₀ : ℝ) where
  center : V
  flat : q center = 1
  unit : N center = 1
  spectrum : ι → Freq → Raw
  represents : ∀ t x i, (X t x i : ℂ) = (center i : ℂ) + synth (spectrum t) x i
  moment : Moment C
  nonneg : 0 ≤ C
  order : 4 ≤ s
  radius : 0 ≤ r
  slope : 0 ≤ D₀
  size : ∀ t, Cap s (spectrum t) r
  diff : ∀ t u, Cap s (spectrum t - spectrum u) (D₀*δ t u)
  tiny : gain C s * (6*tripleR (gain C s) r) < 1/2

private theorem raw_component (h : Cap s z r) (i : Fin 10) :
    Cap s (fun n => z n i) r := by
  refine ⟨h.1,fun Ω => le_trans ?_ (h.2 Ω)⟩
  refine Finset.sum_le_sum fun n _ => ?_
  have hw : 0 ≤ wt s n := by unfold wt; positivity
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm (z n) i) hw) 2

private theorem synth_component (h : Cap s z r) (m : Moment C) (hs : 4 ≤ s)
    (i : Fin 10) (x : Spatial) :
    synth (fun n => z n i) x = synth z x i := by
  let L : Raw →L[ℂ] ℂ := ContinuousLinearMap.proj i
  change _ = L (synth z x)
  unfold synth
  rw [L.map_tsum (h.absolute m hs x).1.of_norm]
  rfl

namespace GravityRaw

variable (g : GravityRaw s δ X C r D₀)

include g in
theorem small : gain C s*(3*r) < 1 :=
  volume_small_implies_inverse_small (gain_nonneg g.nonneg s) g.radius g.tiny

theorem scalar (i : Fin 10) (t u : ι) :
    Twin s (fun x => (X t x i:ℂ) - (g.center i:ℂ))
      (fun x => (X u x i:ℂ) - (g.center i:ℂ)) r (D₀*δ t u) := by
  have eq (t : ι) (x : Spatial) :
      synth (fun n => g.spectrum t n i) x = (X t x i:ℂ) - (g.center i:ℂ) := by
    rw [synth_component (g.size t) g.moment g.order,g.represents,add_sub_cancel_left]
  exact ⟨_,_,eq t,eq u,raw_component (g.size t) i,raw_component (g.size u) i,
    raw_component (g.diff t u) i⟩

include g in
theorem config : GVector s δ X := by
  intro i
  have h : Controlled s δ (fun t x => X t x i - g.center i) :=
    .of_twin g.radius g.slope (fun t u => by
      simpa only [Complex.ofReal_sub] using g.scalar i t u)
  simpa only [sub_add_cancel] using h.add (.const (g.center i)) g.order

include g in
theorem recip : Controlled s δ (fun t x => (N (X t x))⁻¹) := by
  have hg := gain_nonneg g.nonneg s
  have hr := g.radius
  have hd := g.slope
  have tiny : gain C s*r < 1 := (mul_le_mul_of_nonneg_left
    (show r ≤ 3*r by linarith) hg).trans_lt g.small
  have hp : 0 < 1-gain C s*r := sub_pos.mpr tiny
  refine Controlled.of_twin (A:=1/(1-gain C s*r)) (D:=gain C s*D₀/(1-gain C s*r)^2)
    (by positivity) (by positivity) (fun t u => ?_)
  rw [show gain C s*D₀/(1-gain C s*r)^2 * δ t u =
    gain C s*(D₀*δ t u)/(1-gain C s*r)^2 by ring]
  have e : g.center 6 = 1 := g.unit
  exact reciprocal_pair (f:=fun x => N (X t x)) (g:=fun x => N (X u x))
    g.moment g.nonneg g.order (by simpa only [N,e,Complex.ofReal_one] using g.scalar 6 t u) tiny

include g in
theorem metric :
    (∀ i k, Controlled s δ (fun t x => Physical.inv (X t x) i k)) ∧
    Controlled s δ (fun t x => vol (X t x)) ∧
    Controlled s δ (fun t x => (vol (X t x))⁻¹) :=
  metric_controlled g.moment g.nonneg g.order g.radius g.slope
    (fun t => ⟨g.center,g.flat,fun x i k => g.represents t x (index i k)⟩)
    g.size g.diff g.small g.tiny

include g in
theorem sup_small : 3*(C*r) < 1 := by
  have hg : C ≤ gain C s := by
    unfold gain
    apply le_mul_of_one_le_left g.nonneg
    exact one_le_mul_of_one_le_of_one_le (by norm_num)
      (one_le_mul_of_one_le_of_one_le (by simp) (one_le_pow₀ (by norm_num)))
  have hr := g.radius
  rw [show 3*(C*r) = C*(3*r) by ring]
  exact (mul_le_mul_of_nonneg_right hg (by positivity : 0 ≤ 3*r)).trans_lt g.small

theorem point (t : ι) (x : Spatial) (i : Fin 10) :
    |X t x i - g.center i| ≤ C*r := by
  have eq : ((X t x i - g.center i:ℝ):ℂ) = synth (g.spectrum t) x i := by
    rw [Complex.ofReal_sub,g.represents,add_sub_cancel_left]
  have h := (g.size t).absolute g.moment g.order x
  rw [← Real.norm_eq_abs,← Complex.norm_real,eq]
  exact (norm_le_pi_norm (synth (g.spectrum t) x) i).trans ((norm_tsum_le_tsum_norm h.1).trans h.2)

include g in
theorem positive_lapse (t : ι) (x : Spatial) : 0 < N (X t x) := by
  have h : |N (X t x) - N g.center| ≤ C*r := g.point t x 6
  rw [g.unit] at h
  linarith only [(abs_le.mp h).1,g.sup_small]

end GravityRaw
#print axioms GravityRaw.config
#print axioms GravityRaw.recip
#print axioms GravityRaw.metric
#print axioms GravityRaw.point
#print axioms GravityRaw.positive_lapse
end EMKG.Uniform.Series
