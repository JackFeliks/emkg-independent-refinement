import Synthesis
import Physical

/-! Spectra of the inverse metric in the canonical EMKG variables.
The matrix norm used here is the maximum absolute row sum. -/
noncomputable section
namespace EMKG.Uniform.Series
open EMKG.Full EMKG.Physical
open scoped Matrix.Norms.Operator
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

abbrev MatC := Matrix (Fin 3) (Fin 3) ℂ

def metricC (X : V) : MatC := Complex.ofRealHom.mapMatrix (q X)

theorem identify_inverse (X : V) (M : MatC) (h : metricC X * M = 1) :
    (q X).det ≠ 0 ∧ ∀ i j, M i j = (EMKG.Physical.inv X i j : ℂ) := by
  have hd : (q X).det ≠ 0 := by
    intro hz
    have hh := congrArg Matrix.det h
    rw [Matrix.det_mul,metricC,← Complex.ofRealHom.map_det,hz,map_zero,zero_mul,Matrix.det_one] at hh
    exact zero_ne_one hh
  have hg : metricC X * Complex.ofRealHom.mapMatrix ((q X)⁻¹) = 1 := by
    rw [metricC,← map_mul,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),map_one]
  rw [Matrix.right_inv_eq_right_inv h hg]
  exact ⟨hd,fun _ _ => rfl⟩

def MetricRep (X : Spatial → V) (a : Freq → MatC) : Prop :=
  ∀ x, metricC (X x) = 1 + synth a x

def InverseRep (X : Spatial → V) (u : Freq → MatC) : Prop :=
  ∀ x, (q (X x)).det ≠ 0 ∧ ∀ i j, synth u x i j = (EMKG.Physical.inv (X x) i j : ℂ)

theorem MetricRep.inverse {X : Spatial → V} {a u : Freq → MatC} (rep : MetricRep X a)
    (h : ∀ x, (1 - synth (-a) x) * synth u x = 1 ∧ synth u x * (1 - synth (-a) x) = 1) :
    InverseRep X u := by
  intro x
  apply identify_inverse
  have neg : synth (-a) x = -synth a x := by simp [synth,tsum_neg]
  rw [rep x,← sub_neg_eq_add,← neg]
  exact (h x).1

variable {s : ℕ} {C A r : ℝ} {a d : Freq → MatC} {X Y : Spatial → V}

theorem metric_pair (m : Moment C) (hc : 0 ≤ C) (hs : 4 ≤ s)
    (ex : MetricRep X a) (ey : MetricRep Y d)
    (h : Cap s a r) (h' : Cap s d r) (diff : Cap s (a-d) A) (small : gain C s*r < 1) :
    ∃ u v : Freq → MatC, InverseRep X u ∧ InverseRep Y v ∧
      Cap s u (1/(1-gain C s*r)) ∧ Cap s v (1/(1-gain C s*r)) ∧
      Cap s (u-v) (gain C s * A / (1-gain C s*r)^2) := by
  have delta : Cap s (-a - -d) A := by rw [show -a - -d = -(a-d) by abel]; exact diff.neg
  obtain ⟨u,v,eu,ev,hu,hv,hd⟩ := pointwise_pair m hc hs h.neg h'.neg delta small
  exact ⟨u,v,ex.inverse eu,ey.inverse ev,hu,hv,hd⟩

#print axioms identify_inverse
#print axioms MetricRep.inverse
#print axioms metric_pair

abbrev Raw := Fin 10 → ℂ

/-- Apply the exact diagonal and off-diagonal normalization of q.
The last four (lapse and shift) entries are unused. -/
def assembleLinear : Raw →ₗ[ℂ] MatC where
  toFun z := Matrix.of fun i j =>
    z (EMKG.Physical.index i j) / ((if i = j then 1 else Real.sqrt 2 : ℝ) : ℂ)
  map_add' x y := by ext; simp [add_div]
  map_smul' c x := by ext; simp [mul_div_assoc]

theorem assemble_le (z : Raw) : ‖assembleLinear z‖ ≤ 3 * ‖z‖ := by
  have one (i j : Fin 3) : ‖assembleLinear z i j‖₊ ≤ ‖z‖₊ := by
    change ‖assembleLinear z i j‖ ≤ ‖z‖
    change ‖z (EMKG.Physical.index i j) / ((if i = j then 1 else Real.sqrt 2 : ℝ) : ℂ)‖ ≤ _
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs]
    have big : 1 ≤ |(if i = j then 1 else Real.sqrt 2 : ℝ)| := by
      refine le_trans ?_ (le_abs_self _)
      split_ifs
      · exact le_rfl
      · exact Real.one_le_sqrt.mpr (by norm_num)
    exact (div_le_self (norm_nonneg _) big).trans (norm_le_pi_norm z _)
  have bd : ‖assembleLinear z‖₊ ≤ 3 * ‖z‖₊ := by
    rw [Matrix.linfty_opNNNorm_def]
    refine Finset.sup_le fun i _ => ?_
    exact (Finset.sum_le_sum (fun j _ => one i j)).trans_eq (by simp)
  exact_mod_cast bd

def assemble : Raw →L[ℂ] MatC := assembleLinear.mkContinuous 3 assemble_le

theorem assemble_cap {z : Freq → Raw} (h : Cap s z A) :
    Cap s (fun n => assemble (z n)) (3*A) := by
  refine ⟨mul_nonneg (by norm_num) h.1,?_⟩
  intro Ω
  unfold Budget
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.2 Ω) (sq_nonneg (3:ℝ)))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  rw [← mul_pow,mul_left_comm]
  have hw : 0 ≤ wt s n := by unfold wt; positivity
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (assemble_le _) hw) 2

/-- Only the physical metric slots are prescribed by these expansions.
No smallness requirement on the lapse or the shift is needed here. -/
def RawRep (X : Spatial → V) (z : Freq → Raw) : Prop :=
  ∃ X₀ : V, q X₀ = 1 ∧ ∀ x : Spatial, ∀ i j : Fin 3,
    (X x (EMKG.Physical.index i j) : ℂ) = (X₀ (EMKG.Physical.index i j) : ℂ) +
      synth z x (EMKG.Physical.index i j)

theorem assemble_metric (m : Moment C) (hs : 4 ≤ s)
    {z : Freq → Raw} (h : Cap s z r) (rep : RawRep X z) :
    MetricRep X (fun n => assemble (z n)) := by
  obtain ⟨X₀,h₀,eq⟩ := rep
  intro x
  have comm : synth (fun n => assemble (z n)) x = assemble (synth z x) := by
    unfold synth
    rw [assemble.map_tsum (h.absolute m hs x).1.of_norm]
    exact tsum_congr fun n => (map_smul assemble (phase x n) (z n)).symm
  have unit : metricC X₀ = 1 := by rw [metricC,h₀,map_one]
  rw [comm,← unit]
  ext i j
  let c := (if i = j then 1 else Real.sqrt 2 : ℝ)
  change ((X x (EMKG.Physical.index i j) / c : ℝ) : ℂ) =
    ((X₀ (EMKG.Physical.index i j) / c : ℝ) : ℂ) + synth z x (EMKG.Physical.index i j) / (c : ℂ)
  rw [Complex.ofReal_div,Complex.ofReal_div,eq x i j,add_div]

theorem physical_inverse (m : Moment C) (hc : 0 ≤ C) (hs : 4 ≤ s)
    {z w : Freq → Raw} (ex : RawRep X z) (ey : RawRep Y w)
    (h : Cap s z r) (h' : Cap s w r) (diff : Cap s (z-w) A) (small : gain C s*(3*r) < 1) :
    ∃ u v : Freq → MatC, InverseRep X u ∧ InverseRep Y v ∧
      Cap s u (1/(1-gain C s*(3*r))) ∧ Cap s v (1/(1-gain C s*(3*r))) ∧
      Cap s (u-v) (gain C s * (3*A) / (1-gain C s*(3*r))^2) := by
  refine metric_pair m hc hs (assemble_metric m hs h ex) (assemble_metric m hs h' ey)
    (assemble_cap h) (assemble_cap h') ?_ small
  have eq : (fun n => assemble (z n)) - (fun n => assemble (w n)) =
      (fun n => assemble ((z-w) n)) := funext fun n => (map_sub assemble (z n) (w n)).symm
  rw [eq]
  exact assemble_cap diff

#print axioms assemble_le
#print axioms assemble_cap
#print axioms assemble_metric
#print axioms physical_inverse
end EMKG.Uniform.Series
