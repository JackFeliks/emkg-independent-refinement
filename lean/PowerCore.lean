import CompressedIBP
import OffBand

/-! A common energy estimate on finite spatial modes. The full coefficient
multiplication can populate every frequency. Its first moment and the
three symmetric flux bounds follow from Sobolev budgets uniformly in the
choice of input modes. -/
noncomputable section
namespace EMKG.Uniform
open Finset TimeRef
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

structure Core (ι H Y : Type) [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (s : ℕ) (m C L : ℝ) where
  x : ι → Freq
  Ω : Finset Freq
  E : Modes ι H →L[ℝ] Y
  P : Y →L[ℝ] Modes ι H
  J : Modes ι H →L[ℝ] Modes ι H
  S : Y →L[ℝ] Y
  B : Fin 3 → Y →L[ℝ] Y
  D : Fin 3 → Modes ι H →L[ℝ] Modes ι H
  R : H →L[ℝ] H
  A : Fin 3 → Freq → H →L[ℝ] H
  out : Y →ₗ[ℝ] Freq → H
  χ : Freq → ℝ
  M : Freq → H →L[ℝ] H
  hx : Function.Injective x
  covers : ∀ i j, x i-x j ∈ Ω
  band : ∀ i, ‖x i‖ ≤ 2*m
  incl : ∀ v, ‖E v‖ ≤ ‖v‖
  coeff : ∀ a, ‖B a‖ ≤ L
  adj : ∀ y h, inner ℝ (P y) h = inner ℝ y (E h)
  symS : ∀ u v, inner ℝ (S u) v = inner ℝ u (S v)
  sym : ∀ a u v, inner ℝ u (S (B a v)) = inner ℝ (S (B a u)) v
  cap : ∀ v, ‖R v‖ ≤ ‖v‖
  linear : ∀ a d v, R (A a d v) = A a d (R v)
  skew : ∀ u v, inner ℝ (R u) v = -inner ℝ u (R v)
  diag : ∀ a u i, D a u i = ((x i a : ℤ) : ℝ) • R (u i)
  conv : ∀ a u i, compressedFlux E P S (B a) u i = ∑ j, A a (x i - x j) (u j)
  budget : ∀ a, Budget s Ω (fun d => ‖A a d‖) L
  bounded : ∀ n, |χ n| ≤ 1
  lip : ∀ n p, |χ n - χ p| ≤ ‖n-p‖/m
  iso : ∀ v, HasSum (fun n => ‖out v n‖^2) (‖v‖^2)
  lifted : ∀ v n, out (E (J (P v))) n = χ n • out v n
  cut : ∀ z j, J z j = χ (x j) • z j
  smul : ∀ z n, out (S (E z)) n = ∑ j, M (n-x j) (z j)
  sob : ∀ W, Budget s W (fun n => ‖M n‖) L

variable {ι H Y : Type} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {s : ℕ} {m C L : ℝ}

theorem Core.selfAdj (p : Core ι H Y s m C L) (u v : Modes ι H) :
    inner ℝ u (p.J v) = inner ℝ (p.J u) v := by
  rw [PiLp.inner_apply,PiLp.inner_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [p.cut,p.cut,real_inner_smul_left,real_inner_smul_right]

theorem Core.contract (p : Core ι H Y s m C L) (z : Modes ι H) : ‖p.J z‖ ≤ ‖z‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [PiLp.norm_sq_eq_of_L2 _ (p.J z),PiLp.norm_sq_eq_of_L2 _ z]
  refine sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [p.cut,norm_smul,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (p.bounded _)

theorem Core.derivative (p : Core ι H Y s m C L) (z : Modes ι H) (hm : 0 < m)
    (a : Fin 3) : ‖p.D a (p.J z)‖ ≤ 2*m*‖z‖ := by
  refine le_trans (b:=2*m*‖p.J z‖) ?_ (mul_le_mul_of_nonneg_left (p.contract z) (by positivity))
  apply le_of_sq_le_sq _ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2 _ (p.D a (p.J z)),mul_pow,PiLp.norm_sq_eq_of_L2 _ (p.J z),mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_pow,p.diag,norm_smul,Real.norm_eq_abs,← Int.norm_eq_abs]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul ((norm_le_pi_norm (p.x i) a).trans (p.band i)) (p.cap _)
      (norm_nonneg _) (by positivity)) 2

theorem Core.power (p : Core ι H Y s m C L) (z : Modes ι H) (rest : Y) {c : ℝ}
    (hs : 4 ≤ s) (hm : 0 < m) (hc : 1 ≤ C) (hL : 0 ≤ L) (mom : Moment C)
    (big : 10*C*L ≤ c) (rem : ‖rest‖ ≤ c*‖z‖) :
    inner ℝ (p.P (p.S (p.E z))) (p.J (p.P (principalSum p.E p.B p.D (p.J z) + rest))) ≤
      (c+2*c^2)*‖z‖^2 := by
  have high : L ≤ C*L := le_mul_of_one_le_left hL hc
  have cl : C*L ≤ c := by linarith only [big,high,hL]
  have hc' : 0 ≤ c := hL.trans (high.trans cl)
  have size : 2 * ∑ a, ‖p.B a‖ ≤ c := by
    have sb : (∑ a, ‖p.B a‖) ≤ 3*L := by
      refine (sum_le_sum (s:=univ) (fun a _ => p.coeff a)).trans_eq ?_
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      push_cast
      ring
    linarith only [high,hL,big,sb]
  obtain ⟨comm,mult,_⟩ := off_band p.x p.E p.P p.J p.S p.out p.χ p.M hs hm hc hL mom p.hx
    p.bounded p.lip p.iso p.lifted p.cut p.smul p.sob z
  exact full_power p.E p.P p.J p.S p.B p.D z rest hm hc' p.adj p.selfAdj p.symS p.sym
    (comm.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right cl hm.le) (norm_nonneg _)))
    (principal_growth p.E p.J p.B p.D z hm p.incl (p.derivative z hm) size)
    (compressed_ibp_le p.x p.Ω p.E p.P p.S p.B p.D p.R p.A (p.J z) hs mom hL p.hx p.covers
      p.adj p.sym p.cap p.linear p.skew p.diag p.conv p.budget (by linarith only [hL,high,big]))
    (p.contract z) (mult.trans (mul_le_mul_of_nonneg_right cl (norm_nonneg _))) rem

#print axioms Core.selfAdj
#print axioms Core.contract
#print axioms Core.derivative
#print axioms Core.power
end EMKG.Uniform
