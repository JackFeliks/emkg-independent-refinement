import Young
noncomputable section
namespace EMKG.Uniform
open Finset TimeRef
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {ι H : Type} [Fintype ι] [NormedAddCommGroup H]

def Size (s : ℕ) (x : ι → Freq) (g : ι → ℝ) (B : ℝ) : Prop :=
  (∑ j, (wt s (x j)*g j)^2) ≤ B^2

theorem Moment.state {C : ℝ} (m : Moment C) {s : ℕ} (hs : 4 ≤ s)
    (x : ι → Freq) (hx : Function.Injective x) (g : ι → ℝ) {B : ℝ} (hb : 0 ≤ B)
    (bd : Size s x g B) : ∑ j, (1+‖x j‖)*g j ≤ C*B := by
  classical
  let f := Function.extend x g (fun _ => 0)
  have he (j : ι) : f (x j) = g j := hx.extend_apply g _ _
  have sub : Budget s (univ.image x) f B := by
    unfold Budget
    rw [sum_image hx.injOn]
    simpa only [he] using (show (∑ j, (wt s (x j)*g j)^2) ≤ B^2 from bd)
  have a := m s hs _ f B hb sub
  rw [sum_image hx.injOn] at a
  simpa only [he] using a

def gain (C : ℝ) (s : ℕ) := 2*(((s:ℝ)+1)*2^s)*C

theorem gain_nonneg {C : ℝ} (hc : 0 ≤ C) (s : ℕ) : 0 ≤ gain C s := by
  unfold gain
  positivity

theorem mixed {C A B : ℝ} (m : Moment C) (ha : 0 ≤ A) (hb : 0 ≤ B)
    {s t : ℕ} (hs : 4 ≤ s) (ht : 4 ≤ t)
    (x : ι → Freq) (hx : Function.Injective x) (Ω : Finset Freq)
    (cov : ∀ i j, x i-x j ∈ Ω) (f : Freq → ℝ) (g h : ι → ℝ)
    (hf : ∀ d, 0 ≤ f d) (hg : ∀ j, 0 ≤ g j) (hh : ∀ i, 0 ≤ h i)
    (af : Budget s Ω f A) (bg : Size t x g B)
    (ker : ι → ι → ℝ)
    (dom : ∀ i, h i ≤ ∑ j, ker i j * (f (x i - x j) * g j))
    (bound : ∀ i j, ker i j ≤ ((s:ℝ)+1)*2^s *
       ((1+‖x i-x j‖)*wt t (x j)+wt s (x i-x j)*(1+‖x j‖))) :
    ∑ i, (h i)^2 ≤ (gain C s * A * B)^2 := by
  let k := ((s:ℝ)+1)*2^s
  let F := fun d => (1+‖d‖)*f d
  let G := fun j => (1+‖x j‖)*g j
  let u := fun i => ∑ j, F (x i-x j)*(wt t (x j)*g j)
  let v := fun i => ∑ j, (wt s (x i-x j)*f (x i-x j))*G j
  have pf (d) : 0 ≤ F d := mul_nonneg (by positivity) (hf d)
  have pg (j) : 0 ≤ G j := mul_nonneg (by positivity) (hg j)
  have lu : ∑ i, u i ^ 2 ≤ (C*A)^2*B^2 :=
    (young_left x hx Ω cov F (fun j => wt t (x j)*g j) pf).trans
      (mul_le_mul (pow_le_pow_left₀ (sum_nonneg fun d _ => pf d) (m s hs Ω f A ha af) 2)
        bg (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
  have lv : ∑ i, v i ^ 2 ≤ (C*B)^2*A^2 :=
    (young_right x hx Ω cov (fun d => wt s d*f d) G pg).trans
      (mul_le_mul (pow_le_pow_left₀ (sum_nonneg fun j _ => pg j) (m.state ht x hx g hb bg) 2)
        af (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
  have one (i : ι) : h i ≤ k*(u i+v i) := by
    refine (dom i).trans ?_
    unfold u v
    rw [← sum_add_distrib,mul_sum]
    refine sum_le_sum fun j _ => (mul_le_mul_of_nonneg_right (bound i j)
      (mul_nonneg (hf _) (hg j))).trans_eq ?_
    unfold k F G
    ring
  have two (i : ι) : h i ^ 2 ≤ k^2*(2*(u i^2 + v i^2)) := by
    refine (pow_le_pow_left₀ (hh i) (one i) 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (u i-v i)]) (sq_nonneg k)
  refine (sum_le_sum (fun i _ => two i)).trans ?_
  rw [← mul_sum,← mul_sum,sum_add_distrib]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add lu lv) (by norm_num : (0:ℝ) ≤ 2)) (sq_nonneg k)).trans_eq ?_
  unfold gain k
  ring

#print axioms Moment.state
#print axioms mixed
end EMKG.Uniform
