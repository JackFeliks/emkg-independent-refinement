import TorusVector
import TorusRepresentative
import UniformFamily

/-! Assembly of matrix kernels from families of controlled real scalar
entries. The constants are sums over fibre indices only. They are
independent of every Fourier cutoff and both family parameters. -/

noncomputable section
namespace EMKG.Uniform.Torus
open Projection MeasureTheory UnitAddTorus EMKG.Full
open scoped ENNReal Real
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

open Series

variable {α ι : Type} [Fintype α] {s : ℕ} {δ : ι → ι → ℝ}

def op (a : α → α → Freq → ℂ) (n : Freq) : Fibre α →L[ℝ] Fibre α :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : α => ℂ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => ∑ j, (leftMul (a i j n)).comp (PiLp.proj 2 (fun _ : α => ℂ) j))

theorem op_apply (a : α → α → Freq → ℂ) (n : Freq) (z : Fibre α) (i : α) :
    op a n z i = ∑ j, a i j n * z j := by
  change (∑ j, (leftMul (a i j n)).comp (PiLp.proj 2 (fun _ : α => ℂ) j)) z = _
  rw [_root_.sum_apply]
  rfl

theorem op_bound (a : α → α → Freq → ℂ) (n : Freq) :
    ‖op a n‖ ≤ ∑ i, ∑ j, ‖a i j n‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  have h (v : Fibre α) : ‖v‖ ≤ ∑ i, ‖v i‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _
  refine (h _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [op_apply,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le _ _) (norm_nonneg _)

theorem op_sub (a b : α → α → Freq → ℂ) : op a - op b = op (a-b) := by
  funext n
  apply ContinuousLinearMap.ext
  intro z
  ext1 i
  simp only [Pi.sub_apply,_root_.sub_apply,PiLp.sub_apply,op_apply,sub_mul,
    Finset.sum_sub_distrib]

private theorem cap_sum {f : α → Freq → ℝ} {B : α → ℝ} (h : ∀ i, Cap s (f i) (B i)) :
    Cap s (fun n => ∑ i, f i n) (∑ i, B i) := by
  classical
  have aux (Ω : Finset α) : Cap s (fun n => ∑ i ∈ Ω, f i n) (∑ i ∈ Ω, B i) := by
    induction Ω using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact cap_zero _
    | @insert i Ω hi ih =>
      simp only [Finset.sum_insert hi]
      exact (h i).add ih
  exact aux Finset.univ

theorem cap_op {a : α → α → Freq → ℂ} {B : α → α → ℝ}
    (h : ∀ i j, Cap s (a i j) (B i j)) : Cap s (op a) (∑ i, ∑ j, B i j) := by
  have e (i j : α) : Cap s (fun n => ‖a i j n‖) (B i j) := by
    simpa only [Cap,Real.norm_of_nonneg (norm_nonneg _)] using h i j
  have all := cap_sum (fun i => cap_sum (e i))
  refine ⟨all.1,fun Ω => le_trans ?_ (all.2 Ω)⟩
  refine Finset.sum_le_sum fun n _ => ?_
  have hw : 0 ≤ wt s n := by unfold wt; positivity
  have hb : ‖op a n‖ ≤ ‖∑ i, ∑ j, ‖a i j n‖‖ :=
    (op_bound a n).trans (by rw [Real.norm_eq_abs]; exact le_abs_self _)
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hb hw) 2

def Realizes (s : ℕ) (f : α → α → Spatial → ℝ) (a : α → α → Freq → ℂ) (A : ℝ) : Prop :=
  Cap s (op a) A ∧ (∀ i j, Summable (fun n => ‖a i j n‖)) ∧
    ∀ i j x, Series.synth (a i j) x = f i j x

private theorem abs_cap {a : Freq → ℂ} {A : ℝ} (hs : 4 ≤ s) (ha : Cap s a A) :
    Summable (fun n => ‖a n‖) := by
  obtain ⟨C,_,m⟩ := moment_exists
  simpa only [norm_smul,Series.phase,Complex.norm_exp_ofReal_mul_I,one_mul] using
    (ha.absolute m hs 0).1

theorem spectrum {f : α → α → ι → Spatial → ℝ} (hs : 4 ≤ s)
    (hf : ∀ i j, Controlled s δ (f i j)) :
    ∃ A D, 0 ≤ A ∧ 0 ≤ D ∧ ∀ t u, ∃ a b,
      Realizes s (fun i j => f i j t) a A ∧ Realizes s (fun i j => f i j u) b A ∧
      Cap s (op a - op b) (D * δ t u) := by
  unfold Controlled at hf
  choose B E hb he pair using hf
  refine ⟨∑ i, ∑ j, B i j,∑ i, ∑ j, E i j,?_,?_,fun t u => ?_⟩
  · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hb i j
  · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => he i j
  have tw := fun i j => pair i j t u
  unfold Twin at tw
  choose a b ea eb ha hb hd using tw
  refine ⟨a,b,⟨cap_op ha,fun i j => abs_cap hs (ha i j),ea⟩,
    ⟨cap_op hb,fun i j => abs_cap hs (hb i j),eb⟩,?_⟩
  rw [op_sub]
  simp only [Finset.sum_mul]
  exact cap_op (a:=a-b) (B:=fun i j => E i j*δ t u) hd

#print axioms op_apply
#print axioms op_bound
#print axioms op_sub
#print axioms cap_op
#print axioms spectrum

end EMKG.Uniform.Torus
