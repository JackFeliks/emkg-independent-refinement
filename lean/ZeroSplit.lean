import TimeJetSymmetry
import Mathlib.Analysis.Normed.Lp.ProdLp

/-! Splitting a derivative into a purely spatial restriction and a time
derivative in the sum norm on time and space. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Set Filter Equiv
open scoped ContDiff Topology
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 8192

abbrev Domain := WithLp 1 (ℝ × Spatial)
def Taxis : Domain := WithLp.toLp 1 (1,0)
def Xinc : Spatial →L[ℝ] Domain :=
  (WithLp.prodContinuousLinearEquiv 1 ℝ ℝ Spatial).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ ℝ Spatial)

theorem Xinc_apply (x : Spatial) : Xinc x = WithLp.toLp 1 ((0:ℝ),x) := rfl
@[simp] theorem Xinc_norm (x : Spatial) : ‖Xinc x‖ = ‖x‖ := by
  simp [Xinc_apply]
@[simp] theorem Taxis_norm : ‖Taxis‖ = 1 := by
  simp [Taxis]

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/- Schwarz symmetries for the sum norm, with arbitrary target type.
The proof follows the smooth argument in TimeJetSymmetry. -/
variable {f : Domain → V}

private theorem domain_slot_derivative (hf : ContDiff ℝ ∞ f) (z : Domain) {k : ℕ}
    (v : Fin (k+1) → Domain) :
    iteratedFDeriv ℝ (k+1) f z v =
      fderiv ℝ (fun y => iteratedFDeriv ℝ k f y (Fin.tail v)) z (v 0) := by
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Domain)
      V (Fin.tail v)
  have H := L.hasFDerivAt.comp z
    (((contDiff_infty.mp hf (k+1)).differentiable_iteratedFDeriv (m:=k)
      (by exact_mod_cast Nat.lt_succ_self k)) z).hasFDerivAt
  exact (congrArg (fun P : Domain →L[ℝ] V => P (v 0)) H.fderiv).symm

private theorem domain_swap_slots (hf : ContDiff ℝ ∞ f) (z : Domain) {k : ℕ}
    (v : Fin (k+2) → Domain) :
    iteratedFDeriv ℝ (k+2) f z (v ∘ swap 0 1) = iteratedFDeriv ℝ (k+2) f z v := by
  have E : Fin.tail (Fin.tail (v ∘ swap 0 1)) = Fin.tail (Fin.tail v) := by
    funext i
    change v (swap 0 (Fin.succ 0) i.succ.succ) = v i.succ.succ
    rw [swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (fun h => Fin.succ_ne_zero i (Fin.succ_injective _ h))]
  let g (y : Domain) := iteratedFDeriv ℝ k f y (Fin.tail (Fin.tail v))
  have hs : ContDiff ℝ ∞ g :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Domain) V
      (Fin.tail (Fin.tail v))).contDiff.comp (contDiff_infty.mpr fun m =>
        (contDiff_infty.mp hf (m+k)).iteratedFDeriv_right (by simp))
  have hd := (contDiff_infty_iff_fderiv.mp hs).2.differentiable (by simp) z
  have he (a b : Domain) :
      fderiv ℝ (fun y => fderiv ℝ g y a) z b = fderiv ℝ (fderiv ℝ g) z b a := by
    let L : (Domain →L[ℝ] V) →L[ℝ] V := ContinuousLinearMap.apply ℝ _ a
    exact congrArg (fun D : Domain →L[ℝ] V => D b)
      (L.hasFDerivAt.comp z hd.hasFDerivAt).fderiv
  simp only [domain_slot_derivative hf (k:=k+1),domain_slot_derivative hf (k:=k),E]
  have A : (v ∘ swap 0 1) 0 = v 1 := by simp
  have B : Fin.tail (v ∘ swap 0 1) 0 = v 0 := by simp [Fin.tail]
  rw [A,B,he,he]
  exact ((contDiff_infty.mp hs 2).contDiffAt.isSymmSndFDerivAt
    (by norm_num [minSmoothness])).eq _ _

private theorem domain_symmetry (hf : ContDiff ℝ ∞ f) (n : ℕ) (z : Domain)
    (v : Fin n → Domain) (σ : Perm (Fin n)) :
    iteratedFDeriv ℝ n f z (v ∘ σ) = iteratedFDeriv ℝ n f z v := by
  induction n generalizing z with
  | zero => rfl
  | succ k ih =>
    have fixed (w : Fin (k+1) → Domain) (τ : Perm (Fin (k+1))) (hτ : τ 0 = 0) :
        iteratedFDeriv ℝ (k+1) f z (w ∘ τ) = iteratedFDeriv ℝ (k+1) f z w := by
      obtain ⟨⟨p,π⟩,rfl⟩ := Perm.decomposeFin.symm.surjective τ
      simp only [Perm.decomposeFin_symm_apply_zero] at hτ
      subst p
      have B : Fin.tail (w ∘ Perm.decomposeFin.symm (0,π)) = Fin.tail w ∘ π := by
        funext i
        simp [Fin.tail]
      rw [domain_slot_derivative hf,domain_slot_derivative hf z w,B]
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
      exact H.trans ((domain_swap_slots hf z (v ∘ π)).trans (fixed v π A))


theorem domain_decompose (z : Domain) : z.fst • Taxis + Xinc z.snd = z := by
  apply (WithLp.prodContinuousLinearEquiv 1 ℝ ℝ Spatial).injective
  change (z.fst • ((1:ℝ),(0:Spatial))) + ((0:ℝ),z.snd) = (z.fst,z.snd)
  simp [Prod.mk_add_mk]

private theorem split_estimate {k : ℕ} (A : Domain [×k]→L[ℝ] V) (M : ℝ)
    (ht : ∀ (v : Fin k → Domain) (i : Fin k), v i = Taxis → ‖A v‖ ≤ M * ∏ j, ‖v j‖)
    (hx : ∀ (v : Fin k → Domain), (∀ j, Xinc (v j).snd = v j) → ‖A v‖ ≤ M * ∏ j, ‖v j‖)
    (s : Finset (Fin k)) (v : Fin k → Domain)
    (h : ∀ j ∉ s, Xinc (v j).snd = v j) : ‖A v‖ ≤ M * ∏ j, ‖v j‖ := by
  induction s using Finset.induction_on generalizing v with
  | empty => exact hx v (fun j => h j (by simp))
  | @insert i s hi ih =>
    let P := ∏ j ∈ (Finset.univ \ {i}), ‖v j‖
    have B (z : Domain) : (∏ j, ‖Function.update v i z j‖) = ‖z‖ * P := by
      have W : (fun j => ‖Function.update v i z j‖) =
          Function.update (fun j => ‖v j‖) i ‖z‖ := by
        funext j
        by_cases H : j = i <;> simp [H]
      rw [W]
      exact Finset.prod_update_of_mem (Finset.mem_univ i) _ _
    have E := B (v i)
    rw [Function.update_eq_self,WithLp.prod_norm_eq_of_L1 (v i)] at E
    have T := ht (Function.update v i Taxis) i (Function.update_self _ _ _)
    have X := ih (Function.update v i (Xinc (v i).snd)) (by
      intro j hj
      by_cases ji : j = i
      · subst j
        rw [Function.update_self]
        rfl
      · rw [Function.update_of_ne ji]
        exact h j (by simp [ji,hj]))
    rw [B,Taxis_norm] at T
    rw [B,Xinc_norm] at X
    have L := A.map_update_add v i ((v i).fst • Taxis) (Xinc (v i).snd)
    rw [domain_decompose,Function.update_eq_self,A.map_update_smul] at L
    rw [L,E]
    apply (norm_add_le _ _).trans
    rw [norm_smul]
    exact (add_le_add (mul_le_mul_of_nonneg_left T (norm_nonneg _)) X).trans_eq (by ring)

/-- No combinatorial factor occurs, because the total cost of splitting
one slot is exactly the sum norm of the original direction. -/
theorem split_bound (hf : ContDiff ℝ ∞ f) (n : ℕ) (y : Spatial) :
    ‖iteratedFDeriv ℝ (n+1) f (Xinc y)‖ ≤
      max ‖iteratedFDeriv ℝ (n+1) (f ∘ Xinc) y‖
        ‖iteratedFDeriv ℝ n (fun z => fderiv ℝ f z Taxis) (Xinc y)‖ := by
  let A := iteratedFDeriv ℝ (n+1) f (Xinc y)
  let B := iteratedFDeriv ℝ n (fun z => fderiv ℝ f z Taxis) (Xinc y)
  let C := iteratedFDeriv ℝ (n+1) (f ∘ Xinc) y
  let M := max ‖C‖ ‖B‖
  have hn : (n : ℕ∞ω) ≤ ∞ := by exact_mod_cast (show (n : ℕ∞) ≤ ⊤ from le_top)
  have hn' : ((n+1 : ℕ) : ℕ∞ω) ≤ ∞ := by
    exact_mod_cast (show ((n+1 : ℕ) : ℕ∞) ≤ ⊤ from le_top)
  have T (v : Fin (n+1) → Domain) (i : Fin (n+1)) (h : v i = Taxis) :
      ‖A v‖ ≤ M * ∏ j, ‖v j‖ := by
    let σ := swap (Fin.last n) i
    let w := v ∘ σ
    have H : w (Fin.last n) = Taxis := by simp [w,σ,h]
    have L : A v = B (Fin.init w) := by
      have G : A v = A w := (domain_symmetry hf (n+1) (Xinc y) v σ).symm
      rw [G]
      unfold A B
      rw [iteratedFDeriv_succ_apply_right,H]
      exact (iteratedFDeriv_clm_apply_const_apply (hf.fderiv_right (m:=∞) (by simp)) hn).symm
    have E : (∏ j, ‖w j‖) = ∏ j, ‖v j‖ := Equiv.prod_comp σ (fun j => ‖v j‖)
    rw [L,← E,Fin.prod_univ_castSucc,H,Taxis_norm,mul_one]
    exact (B.le_opNorm _).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have X (v : Fin (n+1) → Domain) (h : ∀ i, Xinc (v i).snd = v i) :
      ‖A v‖ ≤ M * ∏ j, ‖v j‖ := by
    let w (i : Fin (n+1)) := (v i).snd
    have L : A v = C w := by
      unfold C
      rw [Xinc.iteratedFDeriv_comp_right hf y hn',
        ContinuousMultilinearMap.compContinuousLinearMap_apply]
      exact congrArg A (funext fun i => (h i).symm)
    have E (i : Fin (n+1)) : ‖w i‖ = ‖v i‖ :=
      (Xinc_norm (w i)).symm.trans (congrArg norm (h i))
    rw [L]
    apply (C.le_opNorm _).trans
    simp only [E]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  exact ContinuousMultilinearMap.opNorm_le_bound
    ((norm_nonneg C).trans (le_max_left _ _))
    (fun v => split_estimate A M T X Finset.univ v (by simp))

#print axioms split_bound

end EMKG.Full.Geometry.Charged.Jets
