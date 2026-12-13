import TorusTameSlope

/-! Discrete composition by interpolation of nearest-neighbor values.
Repeated differentiation lowers the composition order by one and costs
a single forward difference of the state. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Torus
open Set Filter
open scoped ContDiff Topology Real
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 24576
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {n m k p q : ℕ} {B C D : ℝ} {a : Grid n → E →L[ℝ] F} {u : Grid n → E}
namespace Tame


variable [FiniteDimensional ℝ E]
open Metric
open scoped Manifold

theorem extension {K Ω : Set E} (hc : IsCompact K) (ho : IsOpen Ω) (hi : K ⊆ Ω)
    {f : E → F} (hf : ContDiffOn ℝ ∞ f Ω) :
    ∃ G : E → F, ContDiff ℝ ∞ G ∧ EqOn G f K := by
  obtain ⟨U,ou,ku,su⟩ := normal_exists_closure_subset hc.isClosed ho hi
  obtain ⟨χ,hχ,out,_⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    𝓘(ℝ,E) (n:=⊤) hc.isClosed (show K ⊆ interior U by rwa [ou.interior_eq])
  have hs : ContDiff ℝ ∞ (fun y => χ y) := χ.contMDiff.contDiff
  refine ⟨fun y => χ y • f y,contDiff_iff_contDiffAt.mpr ?_,?_⟩
  · intro y
    by_cases h : y ∈ closure U
    · exact hs.contDiffAt.smul (hf.contDiffAt (ho.mem_nhds (su h)))
    · apply (contDiffAt_const (c:=(0:F))).congr_of_eventuallyEq
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h] with z hz
      rw [out z (fun a => hz (subset_closure a)),zero_smul]
  · intro y hy
    change χ y • f y = f y
    rw [(hχ.filter_mono (nhds_le_nhdsSet hy)).self_of_nhds,one_smul]

omit [FiniteDimensional ℝ E] in
theorem Control.restrict (h : Control n m k p B C u) {j : ℕ} (hj : j ≤ k) :
    Control n m j p B C u :=
  fun w l => h w (l.trans hj)

theorem order_zero {M : ℝ} {f : E → F} (hf : ContDiff ℝ ∞ f) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} {u : Grid n → E} {B : ℝ}, 1 ≤ B →
      Control n m m 0 B M u → Size n m 0 B C (f ∘ u) := by
  obtain ⟨L,hL⟩ := (isCompact_closedBall (0:E) (Real.sqrt M)).exists_bound_of_continuousOn
    hf.continuous.continuousOn
  refine ⟨L^2+1,by positivity,?_⟩
  intro n u B hb hu
  have H (x) : ‖(f ∘ u) x‖^2 ≤ L^2+1 := by
    have X : ‖u x‖^2 ≤ M := (hu [] (by simp) (by simp)).low (by simp) x
    have U : u x ∈ closedBall (0:E) (Real.sqrt M) := by
      rw [mem_closedBall,dist_zero_right]
      exact Real.le_sqrt_of_sq_le X
    exact (pow_le_pow_left₀ (norm_nonneg _) (hL _ U) 2).trans (by linarith)
  refine ⟨(mean_le H).trans ?_,fun _ => H⟩
  rw [mean_const]
  exact le_mul_of_one_le_right (by positivity) hb

theorem composition (hm : 8 ≤ m) (k : ℕ) (hk : k ≤ m) :
    ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {M : ℝ}, 0 < M →
      ∀ {f : E → F}, ContDiff ℝ ∞ f →
      ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} {u : Grid n → E} {B : ℝ}, 1 ≤ B →
        Control n m m 0 B M u → Control n m k 0 B C (f ∘ u) := by
  induction k with
  | zero =>
    intro F _ _ M _ f hf
    obtain ⟨C,hC,H⟩ := order_zero (m:=m) (M:=M) hf
    refine ⟨C,hC,?_⟩
    intro n u B hb hu w hw _
    have Q : w = [] := List.length_eq_zero_iff.mp (by omega)
    rw [Q]
    exact H hb hu
  | succ k ih =>
    intro F _ _ M hM f hf
    obtain ⟨C,hC,H⟩ := order_zero (m:=m) (M:=M) hf
    obtain ⟨D,hD,J⟩ := ih (by omega) (M:=4*M) (by positivity) (hf.fderiv_right (m:=∞) (by simp))
    refine ⟨C+4^k*(D*M),by positivity,?_⟩
    intro n u B hb hu w hw _
    have bn : 0 ≤ B := le_trans zero_le_one hb
    induction w using List.reverseRecOn with
    | nil => exact (H hb hu).weak bn (le_add_of_nonneg_right (by positivity))
    | append_singleton w i _ =>
      simp only [List.length_append,List.length_singleton] at hw ⊢
      have hwk : w.length ≤ k := by omega
      rw [jet_step]
      apply Size.increment (interp_derivative n i u hf w)
      intro t ht
      have A := (J hb (hu.interp_bound i ht)).restrict hwk
      have V := (hu.restrict (show w.length + 1 ≤ m by omega)).diff i
      have h := product hm hD.le hM.le w A V (by omega) (by omega) (by omega)
      simp only [Nat.add_zero] at h ⊢
      refine h.weak bn ?_
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (show (1:ℝ) ≤ 4 by norm_num) hwk)
        (mul_nonneg hD.le hM.le)).trans (le_add_of_nonneg_left hC.le)

#print axioms composition
#print axioms extension

end Tame
end EMKG.Full.Geometry.Charged.Jets.Torus
