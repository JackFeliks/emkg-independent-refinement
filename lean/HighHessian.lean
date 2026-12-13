import MatterCore

/-! Second variation of the actual signed matter density at zero mesh.
Only the position slots are frozen. The background field need not vanish. -/
noncomputable section
namespace EMKG.Full
open Relative MatterLift Repair.Midpoint Repair.Midpoint.Gauge
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 90000

private def Quadr (f : ℝ → ℝ) (b : ℝ) : Prop :=
  ∃ c a : ℝ, ∀ t : ℝ, f t = c + t*a + t^2*b

private theorem qadd {f g : ℝ → ℝ} {a b : ℝ} (hf : Quadr f a) (hg : Quadr g b) :
    Quadr (fun t => f t + g t) (a+b) := by
  obtain ⟨r,s,h⟩ := hf
  obtain ⟨u,v,k⟩ := hg
  exact ⟨r+u, s+v, fun t => by dsimp only; rw [h, k]; ring⟩

private theorem qscale (r : ℝ) {f : ℝ → ℝ} {a : ℝ} (hf : Quadr f a) :
    Quadr (fun t => r * f t) (r*a) := by
  obtain ⟨s,u,h⟩ := hf
  exact ⟨r*s, r*u, fun t => by dsimp only; rw [h]; ring⟩

private theorem qdiv (r : ℝ) {f : ℝ → ℝ} {a : ℝ} (hf : Quadr f a) :
    Quadr (fun t => f t / r) (a/r) := by
  obtain ⟨s,u,h⟩ := hf
  exact ⟨s/r, u/r, fun t => by dsimp only; rw [h]; simp only [div_eq_mul_inv]; ring⟩

private theorem qsum {ι : Type} [Fintype ι] {f : ℝ → ι → ℝ} {a : ι → ℝ}
    (h : ∀ i, Quadr (fun t => f t i) (a i)) :
    Quadr (fun t => ∑ i, f t i) (∑ i, a i) := by
  unfold Quadr at h
  choose r s H using h
  refine ⟨∑ i, r i, ∑ i, s i, fun t => ?_⟩
  simp only [H, Finset.sum_add_distrib, Finset.mul_sum]

private theorem qprod (x y a b : ℝ) :
    Quadr (fun t => (x + t*a) * (y + t*b)) (a*b) :=
  ⟨x*y,x*b+a*y, fun t => by ring⟩

private theorem qweighted (k x y a b : ℝ) :
    Quadr (fun t => k * (x + t*a) * (y + t*b)) (k*a*b) := by
  simp only [mul_assoc]
  exact qscale k (qprod x y a b)

private theorem qdot (p q a b : Plane) :
    Quadr (fun t => dot (p + t • a) (q + t • b)) (dot a b) := by
  exact qadd (qprod p.1 q.1 a.1 b.1) (qprod p.2 q.2 a.2 b.2)

private theorem sr (e a t : ℝ) (u d w : Plane) :
    scalarReadout e 0 a u (d + t • w) =
      scalarReadout e 0 a u d + t • scalarReadout e 0 0 0 w := by
  ext <;> simp [scalarReadout] <;> ring

private theorem mr (e b c t : ℝ) :
    magneticReadout e 0 (b + t*c) =
      magneticReadout e 0 b + t * magneticReadout e 0 c := by
  simp [magneticReadout]

private theorem oriented_quadr (e μ : ℝ) (q inv : Tensor) (v n : ℝ) (β : Vector)
    (φ p r : Plane) (s z : Signed) (ha : z.1.1 = 0) (hu : z.2.1.1 = 0) :
    Quadr (fun t => orientedEnergy e μ 0 q inv v n β (φ + t • (0 : Plane)) (p+t • r)
      (s+t • z)) (orientedEnergy e μ 0 q inv v n β 0 r z) := by
  simp only [orientedEnergy, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    ha, hu, smul_zero, add_zero, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
    smul_eq_mul, sr, mr]
  apply qadd
  · apply qscale
    apply qadd
    · apply qadd
      · apply qdiv
        apply qadd
        · apply qsum; intro i; apply qsum; intro j; apply qweighted
        · apply qdot
      · apply qscale
        apply qsum; intro i; apply qsum; intro j
        apply qsum; intro k; apply qsum; intro l
        apply qweighted
    · apply qscale
      apply qadd
      · apply qsum; intro i; apply qsum; intro j; apply qscale; apply qdot
      · apply qscale
        simpa only [smul_zero, add_zero] using qdot φ φ 0 0
  · apply qsum; intro i; apply qscale; apply qadd
    · apply qsum; intro j; apply qprod
    · apply qdot

private theorem on_high (e μ : ℝ) (j w : Jet) (h0 : j.1 = 0) (hw : High w) :
    Quadr (fun t => mat e μ (j + t • w)) (mat e μ (0,j.2.1,w.2.2)) := by
  obtain ⟨ht,hg,hφ,ha,hu,hb,hv⟩ := hw
  simp only [mat, localEnergy, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    ht, h0, hg, hφ, smul_zero, add_zero, neg_zero]
  apply qdiv
  apply qadd
  · simpa only [smul_zero, add_zero] using oriented_quadr e μ (Physical.q j.2.1.1)
      (Physical.inv j.2.1.1) (Physical.vol j.2.1.1) (Physical.N j.2.1.1)
      (Physical.shift j.2.1.1) j.2.2.1.1 j.2.2.1.2 w.2.2.1.2 j.2.2.2.1 w.2.2.2.1 ha hu
  · simpa only [smul_zero, add_zero] using oriented_quadr e μ (Physical.q j.2.1.1)
      (Physical.inv j.2.1.1) (Physical.vol j.2.1.1) (Physical.N j.2.1.1)
      (Physical.shift j.2.1.1) j.2.2.1.1 j.2.2.1.2 w.2.2.1.2 j.2.2.2.2 w.2.2.2.2 hb hv

private theorem from_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (j w : E) (b : ℝ) (hs : ∀ t : ℝ, ContDiffAt ℝ 3 f (j + t • w))
    (hq : Quadr (fun t => f (j + t • w)) b) : hess f j w w = 2 * b := by
  obtain ⟨c,a,H⟩ := hq
  have line (t : ℝ) : HasDerivAt (fun s : ℝ => j + s • w) w t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const w).const_add j
  have first (t : ℝ) : grad f (j + t • w) w = a + 2*t*b := by
    have d := ((hs t).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (line t)
    have eq : f ∘ (fun s : ℝ => j + s • w) = fun s => c + s*a + s^2*b := funext H
    rw [eq] at d
    have p := (((hasDerivAt_id' t).mul_const a).const_add c).fun_add
      (((hasDerivAt_id' t).pow 2).mul_const b)
    simpa [grad] using d.unique p
  have hg : ContDiffAt ℝ 2 (grad f) (j + (0:ℝ) • w) := (hs 0).fderiv_right (by norm_num)
  have d := ((hg.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt
    0 (line 0)).clm_apply (hasDerivAt_const (0:ℝ) w)
  have p : HasDerivAt (fun t : ℝ => a + 2*t*b) (2*b) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).const_mul 2).mul_const b).const_add a
  simp only [Function.comp_apply, first, map_zero, add_zero, zero_smul] at d
  exact d.unique p

theorem mat_hess (e μ : ℝ) (j w : Jet) (hj : Domain j) (h0 : j.1 = 0) (hw : High w) :
    hess (mat e μ) j w w = 2 * mat e μ (0,j.2.1,w.2.2) := by
  apply from_line _ _ _ _ _ (on_high e μ j w h0 hw)
  intro t
  apply mat_smooth
  simpa only [Domain, Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst,
    hw.2.1, smul_zero, add_zero] using hj

#print axioms mat_hess
end EMKG.Full

