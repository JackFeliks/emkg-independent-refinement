import TimeJetMonomial
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.GroupTheory.Perm.Fin

/-! Symmetry at smooth germs, before analyticity has been obtained. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Set Filter Physical
open scoped ContDiff Topology
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 8192

open Equiv
variable {f : SpaceTime → CanonicalPoint}

theorem slot_derivative (hf : ContDiff ℝ ∞ f) (z : SpaceTime) {k : ℕ}
    (v : Fin (k+1) → SpaceTime) :
    iteratedFDeriv ℝ (k+1) f z v =
      fderiv ℝ (fun y => iteratedFDeriv ℝ k f y (Fin.tail v)) z (v 0) := by
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => SpaceTime)
      CanonicalPoint (Fin.tail v)
  have H := L.hasFDerivAt.comp z
    (((contDiff_infty.mp hf (k+1)).differentiable_iteratedFDeriv (m:=k)
      (by exact_mod_cast Nat.lt_succ_self k)) z).hasFDerivAt
  exact (congrArg (fun P : SpaceTime →L[ℝ] CanonicalPoint => P (v 0)) H.fderiv).symm

theorem swap_slots (hf : ContDiff ℝ ∞ f) (z : SpaceTime) {k : ℕ}
    (v : Fin (k+2) → SpaceTime) :
    iteratedFDeriv ℝ (k+2) f z (v ∘ swap 0 1) = iteratedFDeriv ℝ (k+2) f z v := by
  have E : Fin.tail (Fin.tail (v ∘ swap 0 1)) = Fin.tail (Fin.tail v) := by
    funext i
    change v (swap 0 (Fin.succ 0) i.succ.succ) = v i.succ.succ
    rw [swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (fun h => Fin.succ_ne_zero i (Fin.succ_injective _ h))]
  let g (y : SpaceTime) := iteratedFDeriv ℝ k f y (Fin.tail (Fin.tail v))
  have hs : ContDiff ℝ ∞ g :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => SpaceTime) CanonicalPoint
      (Fin.tail (Fin.tail v))).contDiff.comp (contDiff_infty.mpr fun m =>
        (contDiff_infty.mp hf (m+k)).iteratedFDeriv_right (by simp))
  have hd := (contDiff_infty_iff_fderiv.mp hs).2.differentiable (by simp) z
  have he (a b : SpaceTime) :
      fderiv ℝ (fun y => fderiv ℝ g y a) z b = fderiv ℝ (fderiv ℝ g) z b a := by
    let L : (SpaceTime →L[ℝ] CanonicalPoint) →L[ℝ] CanonicalPoint := ContinuousLinearMap.apply ℝ _ a
    exact congrArg (fun D : SpaceTime →L[ℝ] CanonicalPoint => D b)
      (L.hasFDerivAt.comp z hd.hasFDerivAt).fderiv
  simp only [slot_derivative hf (k:=k+1),slot_derivative hf (k:=k),E]
  have A : (v ∘ swap 0 1) 0 = v 1 := by simp
  have B : Fin.tail (v ∘ swap 0 1) 0 = v 0 := by simp [Fin.tail]
  rw [A,B,he,he]
  exact ((contDiff_infty.mp hs 2).contDiffAt.isSymmSndFDerivAt
    (by norm_num [minSmoothness])).eq _ _

theorem smooth_symmetry (hf : ContDiff ℝ ∞ f) (n : ℕ) (z : SpaceTime)
    (v : Fin n → SpaceTime) (σ : Perm (Fin n)) :
    iteratedFDeriv ℝ n f z (v ∘ σ) = iteratedFDeriv ℝ n f z v := by
  induction n generalizing z with
  | zero => rfl
  | succ k ih =>
    have fixed (w : Fin (k+1) → SpaceTime) (τ : Perm (Fin (k+1))) (hτ : τ 0 = 0) :
        iteratedFDeriv ℝ (k+1) f z (w ∘ τ) = iteratedFDeriv ℝ (k+1) f z w := by
      obtain ⟨⟨p,π⟩,rfl⟩ := Perm.decomposeFin.symm.surjective τ
      simp only [Perm.decomposeFin_symm_apply_zero] at hτ
      subst p
      have B : Fin.tail (w ∘ Perm.decomposeFin.symm (0,π)) = Fin.tail w ∘ π := by
        funext i
        simp [Fin.tail]
      rw [slot_derivative hf,slot_derivative hf z w,B]
      simp only [Function.comp_apply,Perm.decomposeFin_symm_apply_zero,ih]
    by_cases h : σ 0 = 0
    · exact fixed v σ h
    obtain ⟨i,hi⟩ := Fin.exists_succ_eq_of_ne_zero h
    cases k with
    | zero => exact Fin.elim0 i
    | succ k =>
      let π : Perm (Fin (k+2)) := Perm.decomposeFin.symm (0,swap 0 i)
      have A : π 0 = 0 := by simp [π]
      have B : π 1 = σ 0 := by simp [π,hi]
      let ρ := π * swap 0 1
      have E : (ρ⁻¹ * σ) 0 = 0 := by
        rw [Perm.mul_apply,← B]
        apply ρ.injective
        change ρ (ρ.symm (π 1)) = ρ 0
        rw [Equiv.apply_symm_apply]
        simp [ρ]
      have H := fixed (v ∘ ρ) (ρ⁻¹ * σ) E
      have L : (v ∘ ρ) ∘ ⇑(ρ⁻¹ * σ) = v ∘ σ := by
        funext j
        simp
      rw [L] at H
      exact H.trans ((swap_slots hf z (v ∘ π)).trans (fixed v π A))

#print axioms smooth_symmetry
end EMKG.Full.Geometry.Charged.Jets
