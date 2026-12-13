import Chord

/-! Quadrature with a bound proportional to the squared endpoint errors.
The linear part of the gradient is evaluated at the reference diagonal.
The common motion drops out of both diagonal Hessians. -/
noncomputable section
namespace EMKG.Full.PositiveStep
open Set Filter
open scoped Topology
set_option maxHeartbeats 1300000
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def gap (z : V × V) := z.1 - z.2

theorem gap_chord (a b : V × V) (t : ℝ) :
    gap (chord a b t) = (1-t) • gap a + t • gap b := by
  simp only [gap, chord, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
    Prod.smul_fst, Prod.smul_snd]
  module

theorem gap_bound (a b : V × V) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ‖gap (chord a b t)‖ ≤ ‖gap a‖ + ‖gap b‖ := by
  rw [gap_chord]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ht.1, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (by linarith [ht.1]))
    (mul_le_of_le_one_left (norm_nonneg _) ht.2)

private def approx (B : V × V →L[ℝ] V × V →L[ℝ] ℝ) (d : V × V) :
    V × V →ₗ[ℝ] ℝ where
  toFun z := B (gap z, 0) d
  map_add' x y := by
    have e : (gap (x+y), (0:V)) = (gap x, (0:V)) + (gap y, (0:V)) := by
      ext <;> simp [gap]
      abel
    rw [e, map_add, add_apply]
  map_smul' c x := by
    have e : (gap (c • x), (0:V)) = c • (gap x, (0:V)) := by
      ext <;> simp [gap,smul_sub]
    rw [e, map_smul, smul_apply, RingHom.id_apply]

theorem midpoint_estimate {g : V × V → ℝ} {S : Set V}
    (hc : IsCompact S) (hv : Convex ℝ S)
    (hg : ∀ p ∈ S ×ˢ S, ContDiffAt ℝ 3 g p)
    (hz : ∀ y ∈ S, ∀ᶠ z in 𝓝 y, fderiv ℝ g (z, z) = 0) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ a ∈ S ×ˢ S, ∀ b ∈ S ×ˢ S,
      |g b - g a - fderiv ℝ g (chord a b (1/2)) (b-a)| ≤
        R * ‖b-a‖ * (‖gap a‖^2 + ‖gap b‖^2) := by
  obtain ⟨C,hC,quad,lip,zero⟩ := diagonal_control hc hv hg hz
  refine ⟨8*C,by positivity,?_⟩
  intro a ha b hb
  let H := fderiv ℝ (fderiv ℝ g)
  let A := approx (H (a.2,a.2)) (b-a)
  let ρ := ‖gap a‖ + ‖gap b‖
  let M := 2*C*‖b-a‖*ρ^2
  have sm (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      DifferentiableAt ℝ g (chord a b t) :=
    (hg _ (chord_mem hv ha hb ht)).differentiableAt (by norm_num)
  have nn : 0 ≤ ρ := by unfold ρ; positivity
  have err (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      |fderiv ℝ g (chord a b t) (b-a) - A (chord a b t)| ≤ M := by
    let z := chord a b t
    have mem : z ∈ S ×ˢ S := chord_mem hv ha hb ht
    let Y := (z.2,z.2)
    let X := (a.2,a.2)
    let e := (gap z,(0:V))
    let δ := (gap (b-a),(0:V))
    have ev : ‖e‖ ≤ ρ := by
      simpa only [e,Prod.norm_mk,norm_zero,max_eq_left (norm_nonneg _)] using
        (show ‖gap z‖ ≤ ρ from gap_bound a b ht)
    have de : ‖δ‖ ≤ ρ := by
      have hh : gap (b-a) = gap b - gap a := by
        simp only [gap, Prod.fst_sub, Prod.snd_sub]
        abel
      simp only [δ,hh,Prod.norm_mk,norm_zero,max_eq_left (norm_nonneg _)]
      exact (norm_sub_le _ _).trans_eq (add_comm _ _)
    have dist : ‖Y-X‖ ≤ ‖b-a‖ := by
      have h : ‖z-a‖ ≤ ‖b-a‖ := by
        rw [show z-a = t • (b-a) by unfold z chord; abel, norm_smul,
          Real.norm_of_nonneg ht.1]
        exact mul_le_of_le_one_left (norm_nonneg _) ht.2
      simpa only [Y,X,Prod.mk_sub_mk,Prod.norm_mk,max_self,Prod.snd_sub] using
        ((norm_snd_le (z-a)).trans h)
    have q : ‖fderiv ℝ g z - H Y e‖ ≤ C * ρ^2 := by
      have he : ‖gap z‖ ≤ ρ := gap_bound a b ht
      exact (quad _ mem.1 _ mem.2).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) he 2) hC)
    have l : ‖H Y - H X‖ ≤ C * ‖b-a‖ :=
      (lip Y ⟨mem.2,mem.2⟩ X ⟨ha.2,ha.2⟩).trans (mul_le_mul_of_nonneg_left dist hC)
    have diag : (H Y - H X) e (b-a) = (H Y - H X) e δ := by
      have split : b-a = δ + ((b-a).2,(b-a).2) := by
        ext <;> simp [δ,gap]
      rw [split, map_add, sub_apply, sub_apply, sub_apply,zero _ mem.2,zero _ ha.2]
      ring
    have h1 := ((fderiv ℝ g z - H Y e).le_opNorm (b-a)).trans
      (mul_le_mul_of_nonneg_right q (norm_nonneg _))
    have h2 := (((H Y-H X) e).le_opNorm δ).trans
      (mul_le_mul (((H Y-H X).le_opNorm e).trans
          (mul_le_mul l ev (norm_nonneg _) (by positivity))) de (norm_nonneg _) (by positivity))
    have split : fderiv ℝ g z (b-a) - A z =
        (fderiv ℝ g z - H Y e) (b-a) + (H Y-H X) e δ := by
      rw [← diag, sub_apply, sub_apply, sub_apply]
      change _ - H X e (b-a) = _
      ring
    rw [show chord a b t = z from rfl,split,← Real.norm_eq_abs]
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by unfold M; ring))
  refine (chord_integrate sm A err).trans ?_
  have h : ρ^2 ≤ 2*(‖gap a‖^2+‖gap b‖^2) := by
    unfold ρ
    nlinarith [sq_nonneg (‖gap a‖ - ‖gap b‖)]
  unfold M
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ 4*C*‖b-a‖ by positivity)]

#print axioms gap_chord
#print axioms gap_bound
#print axioms midpoint_estimate
end EMKG.Full.PositiveStep
