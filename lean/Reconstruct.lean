import Trajectory

/-! Affine reconstruction in the observed root mean square. The grid
estimates generalize AffineTime to arbitrary shifts. All derivative
assumptions concern the reference observations on one closed time cell. -/
noncomputable section
namespace EMKG.Full.PositiveStep
open Set
open Repair.Midpoint.Gauge (Shifts)
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

def affine {G : Type} (θ : ℝ) (x y : Phase G) := (1-θ) • x + θ • y

def observedRms {G : Type} [Fintype G] (T : Shifts G) (h : ℝ) (z : Phase G) :=
  Real.sqrt (defectSq T h z / (Fintype.card G:ℝ))

section Grid
variable {G : Type} [Fintype G] [Nonempty G] {T : Shifts G} {h : ℝ}
variable {a b : Phase G} {A B D θ : ℝ}

theorem observed_sq_iff (T : Shifts G) (h : ℝ) (z : Phase G) (ha : 0 ≤ A) :
    observedRms T h z ≤ A ↔ (∑ i, ‖J T h i z‖ ^ 2) ≤ A^2 * (Fintype.card G : ℝ) := by
  rw [observedRms, Real.sqrt_le_iff, and_iff_right ha,
    div_le_iff₀ (by positivity : 0 < (Fintype.card G : ℝ))]
  rfl

theorem observed_add (ha : observedRms T h a ≤ A) (hb : observedRms T h b ≤ B) :
    observedRms T h (a+b) ≤ A+B := by
  have pa : 0 ≤ A := le_trans (Real.sqrt_nonneg _) ha
  have pb : 0 ≤ B := le_trans (Real.sqrt_nonneg _) hb
  let x (i : G) := ‖J T h i a‖
  let y (i : G) := ‖J T h i b‖
  let m := (Fintype.card G : ℝ)
  have p : ∑ i, (x i)^2 ≤ A^2*m := (observed_sq_iff T h a pa).mp ha
  have q : ∑ i, (y i)^2 ≤ B^2*m := (observed_sq_iff T h b pb).mp hb
  have cross : ∑ i, x i * y i ≤ A * B * m := by
    have pm : 0 ≤ m := by unfold m; positivity
    have s := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
    have t := mul_le_mul p q (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    have u : (∑ i, x i * y i)^2 ≤ (A * B * m)^2 := (s.trans t).trans_eq (by ring)
    exact le_of_sq_le_sq u (by positivity)
  apply (observed_sq_iff T h _ (add_nonneg pa pb)).mpr
  have e (i : G) : ‖J T h i (a+b)‖^2 ≤ (x i)^2 + (y i)^2 + 2*(x i*y i) := by
    rw [map_add]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans_eq (by unfold x y; ring)
  refine (Finset.sum_le_sum (fun i _ => e i)).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
  change _ ≤ (A+B)^2 * m
  linarith only [p,q,cross]

theorem observed_scale (ha : observedRms T h a ≤ A) (hθ : 0 ≤ θ) :
    observedRms T h (θ • a) ≤ θ * A := by
  have pa : 0 ≤ A := le_trans (Real.sqrt_nonneg _) ha
  apply (observed_sq_iff T h _ (mul_nonneg hθ pa)).mpr
  simp only [map_smul,norm_smul,Real.norm_of_nonneg hθ,mul_pow,← Finset.mul_sum,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((observed_sq_iff T h a pa).mp ha) (sq_nonneg _)

theorem observed_affine {u v w : Phase G} (hθ : θ ∈ Icc 0 1)
    (left : observedRms T h (a-u) ≤ B) (right : observedRms T h (b-v) ≤ B)
    (defect : observedRms T h (affine θ u v - w) ≤ D) :
    observedRms T h (affine θ a b - w) ≤ B + D := by
  have p := observed_add (observed_add (observed_scale left (sub_nonneg.mpr hθ.2))
    (observed_scale right hθ.1)) defect
  have eq : affine θ a b - w =
      (1-θ) • (a-u) + θ • (b-v) + (affine θ u v - w) := by unfold affine; module
  rw [eq]
  exact p.trans_eq (by ring)
end Grid

/-- Subtract the initial tangent and apply the mean value bound separately
to the two distances from the interpolation point. No division by k occurs. -/
theorem reference_cell {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k t θ L : ℝ} (f v : ℝ → E) (hk : 0 ≤ k) (hθ : θ ∈ Icc (0:ℝ) 1) (hL : 0 ≤ L)
    (der : ∀ s ∈ Icc t (t+k), HasDerivWithinAt f (v s) (Icc t (t+k)) s)
    (lip : ∀ s ∈ Icc t (t+k), ‖v s - v t‖ ≤ L*|s-t|) :
    ‖(1-θ) • f t + θ • f (t+k) - f (t+θ*k)‖ ≤ 2*θ*(1-θ)*L*k^2 := by
  let g (s : ℝ) := f s - s • v t
  have dg (s : ℝ) (hs : s ∈ Icc t (t+k)) :
      HasDerivWithinAt g (v s - v t) (Icc t (t+k)) s := by
    simpa only [g,one_smul] using!
      (der s hs).fun_sub (((hasDerivAt_id' s).smul_const (v t)).hasDerivWithinAt)
  have bd (s : ℝ) (hs : s ∈ Icc t (t+k)) : ‖v s - v t‖ ≤ L*k := by
    refine (lip s hs).trans (mul_le_mul_of_nonneg_left ?_ hL)
    rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]
    linarith only [hs.2]
  have ht : t ≤ t+k := le_add_of_nonneg_right hk
  have hw : t+θ*k ∈ Icc t (t+k) :=
    ⟨le_add_of_nonneg_right (mul_nonneg hθ.1 hk),
      add_le_add_right (mul_le_of_le_one_left hk hθ.2) t⟩
  have hl := (convex_Icc t (t+k)).norm_image_sub_le_of_norm_hasDerivWithin_le dg bd
    (left_mem_Icc.mpr ht) hw
  have hr := (convex_Icc t (t+k)).norm_image_sub_le_of_norm_hasDerivWithin_le dg bd
    hw (right_mem_Icc.mpr ht)
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hw.1),norm_sub_rev (g (t+θ*k))] at hl
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hw.2)] at hr
  have eq : (1-θ) • f t + θ • f (t+k) - f (t+θ*k) =
      (1-θ) • (g t-g (t+θ*k)) + θ • (g (t+k)-g (t+θ*k)) := by unfold g; module
  rw [eq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hθ.2),Real.norm_of_nonneg hθ.1]
  exact (add_le_add (mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hθ.2))
    (mul_le_mul_of_nonneg_left hr hθ.1)).trans_eq (by ring)

/-- Time interpolation adds at most 2θ(1−θ)L k² to the larger endpoint bound. -/
theorem reconstruct_precise {G : Type} [Fintype G] [Nonempty G] (T : Shifts G)
    (h k t θ B L : ℝ) (x y : Phase G) (f : ℝ → Phase G) (v : G → ℝ → Jet)
    (hk : 0 ≤ k) (hθ : θ ∈ Icc (0:ℝ) 1) (hL : 0 ≤ L)
    (der : ∀ i s, s ∈ Icc t (t+k) →
      HasDerivWithinAt (fun z => J T h i (f z)) (v i s) (Icc t (t+k)) s)
    (lip : ∀ i s, s ∈ Icc t (t+k) → ‖v i s - v i t‖ ≤ L*|s-t|)
    (left : observedRms T h (x-f t) ≤ B*(h^2+k^2))
    (right : observedRms T h (y-f (t+k)) ≤ B*(h^2+k^2)) :
    observedRms T h (affine θ x y - f (t+θ*k)) ≤ B*(h^2+k^2)+2*θ*(1-θ)*L*k^2 := by
  apply observed_affine hθ left right
  have pos : 0 ≤ 2*θ*(1-θ)*L*k^2 := by
    have p := hθ.1
    have q := sub_nonneg.mpr hθ.2
    positivity
  apply (observed_sq_iff T h _ pos).mpr
  have point (i : G) :
      ‖J T h i (affine θ (f t) (f (t+k)) - f (t+θ*k))‖ ≤ 2*θ*(1-θ)*L*k^2 := by
    rw [affine,map_sub,map_add,map_smul,map_smul]
    exact reference_cell (fun z => J T h i (f z)) (v i) hk hθ hL (der i) (lip i)
  refine (Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (point i) 2)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm]

/-- A mesh-independent second-order bound throughout the closed cell. -/
theorem reconstruct {G : Type} [Fintype G] [Nonempty G] (T : Shifts G)
    (h k t θ B L : ℝ) (x y : Phase G) (f : ℝ → Phase G) (v : G → ℝ → Jet)
    (hk : 0 ≤ k) (hθ : θ ∈ Icc (0:ℝ) 1) (hL : 0 ≤ L)
    (der : ∀ i s, s ∈ Icc t (t+k) →
      HasDerivWithinAt (fun z => J T h i (f z)) (v i s) (Icc t (t+k)) s)
    (lip : ∀ i s, s ∈ Icc t (t+k) → ‖v i s - v i t‖ ≤ L*|s-t|)
    (left : observedRms T h (x-f t) ≤ B*(h^2+k^2))
    (right : observedRms T h (y-f (t+k)) ≤ B*(h^2+k^2)) :
    observedRms T h (affine θ x y - f (t+θ*k)) ≤ (B+2*L)*(h^2+k^2) := by
  refine (reconstruct_precise T h k t θ B L x y f v hk hθ hL der lip left right).trans ?_
  have p : 2*θ*(1-θ) ≤ 2 := by nlinarith only [sq_nonneg (θ-1/2)]
  linarith only [mul_le_mul_of_nonneg_right p (show 0 ≤ L*k^2 by positivity),
    show 0 ≤ L*h^2 by positivity]

#print axioms observed_sq_iff
#print axioms observed_add
#print axioms observed_scale
#print axioms observed_affine
#print axioms reference_cell
#print axioms reconstruct_precise
#print axioms reconstruct
end EMKG.Full.PositiveStep
