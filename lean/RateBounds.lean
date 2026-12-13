import RateInitial
import TimeJetTaylor

/-! Uniform finite-order estimates over the closed period cube.
The constants can depend on the solution and the length of the slab. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Set MeasureTheory ConstraintContact
open scoped ContDiff
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {f : Fields}

def NearBounds (f : Fields) (T C : ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ x ∈ cube, |hamC 1 2 1 f (t,x)| ≤ C*t^2 ∧
    (∀ i, |momC 1 2 f i (t,x)| ≤ C*t^2) ∧ |πN f (t,x)| ≤ C*t^3 ∧
    ∀ i, |πB f i (t,x)| ≤ C*t^3

theorem scalar_flat_bound {u : Scalar} {n : ℕ} (hu : ContDiff ℝ ∞ u) (T : ℝ) (F : Flat n u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ x ∈ cube, |u (t,x)| ≤ C*t^n := by
  have K : IsCompact (Icc 0 T ×ˢ cube) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M,B⟩ := K.exists_bound_of_continuousOn (smooth_D hu n).continuous.continuousOn
  have Z : ContDiff ℝ ∞ (0 : Scalar) := contDiff_const
  have E : Contact n u 0 := Linked.agrees (asZ hu F)
  refine ⟨max M 0 / (n.factorial : ℝ),div_nonneg (le_max_right _ _) (by positivity),?_⟩
  intro t ht x hx
  have L (r : ℝ) (hr : r ∈ Icc 0 T) : ‖D n u (r,x) - D n (0 : Scalar) (r,x)‖ ≤ max M 0 := by
    rw [scalar_zero_D,Pi.zero_apply,sub_zero]
    exact (B (r,x) ⟨hr,hx⟩).trans (le_max_left _ _)
  simpa only [Pi.zero_apply,sub_zero,Real.norm_eq_abs] using contact_bound_at hu Z E L t ht

private theorem axis_bound {u : Axis → Scalar} {n : ℕ}
    (hu : ∀ i, ContDiff ℝ ∞ (u i)) (T : ℝ) (F : ∀ i, Flat n (u i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ x ∈ cube, ∀ i, |u i (t,x)| ≤ C*t^n := by
  choose C hC B using fun i => scalar_flat_bound (hu i) T (F i)
  refine ⟨∑ i, C i,Finset.sum_nonneg (fun i _ => hC i),?_⟩
  intro t ht x hx i
  exact (B i t ht x hx).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f:=C) (fun j _ => hC j) (Finset.mem_univ i)) (pow_nonneg ht.1 _))

theorem near_bounds (hf : RegularFields f) (T : ℝ)
    (G : GeometricFlat 1 2 1 f 2) (P : PrimaryFlat f 3) :
    ∃ C : ℝ, 0 ≤ C ∧ NearBounds f T C := by
  obtain ⟨A,a,h⟩ := scalar_flat_bound (hamC_smooth 1 2 1 hf) T G.1
  obtain ⟨B,b,m⟩ := axis_bound (fun i => momC_smooth 1 2 i hf) T G.2
  obtain ⟨C,c,p⟩ := scalar_flat_bound (πN_smooth hf) T P.1
  obtain ⟨D,d,q⟩ := axis_bound (πB_smooth hf) T P.2
  refine ⟨A+B+C+D,by positivity,?_⟩
  intro t ht x hx
  have L := pow_nonneg ht.1 3
  exact ⟨(h t ht x hx).trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg t)),
    fun i => (m t ht x hx i).trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg t)),
    (p t ht x hx).trans (mul_le_mul_of_nonneg_right (by linarith) L),
    fun i => (q t ht x hx i).trans (mul_le_mul_of_nonneg_right (by linarith) L)⟩

/-- Squaring doubles the order. The coefficient uses the unnormalized
volume of the period cube and all four primary momentum components. -/
theorem monitor_power (hf : RegularFields f) {t C : ℝ} {n : ℕ}
    (P : ∀ x ∈ cube, |πN f (t,x)| ≤ C*t^n ∧ ∀ i, |πB f i (t,x)| ≤ C*t^n) :
    0 ≤ monitor f t ∧ monitor f t ≤ (4*C^2*spatialIntegral (fun _ => 1) 0)*t^(2*n) := by
  refine ⟨integral_nonneg (fun _ => squares_nonneg _ _ _),?_⟩
  have K : IsCompact cube := isCompact_Icc
  have U := (squares_smooth (πN_smooth hf) (πB_smooth hf)).continuous
  have bound (x : Spatial) (hx : x ∈ cube) :
      squares (πN f) (πB f) (t,x) ≤ 4*C^2*t^(2*n) * 1 := by
    have B {a : ℝ} (h : |a| ≤ C*t^n) : a*a ≤ (C*t^n)^2 := by
      rw [← sq,← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h _
    have N := B (P x hx).1
    have M := fun i => B ((P x hx).2 i)
    unfold squares
    rw [mul_comm 2 n,pow_mul]
    linarith only [N,M 0,M 1,M 2]
  have V : Continuous (fun _ : SpaceTime => 4*C^2*t^(2*n)*1) := continuous_const
  have I := setIntegral_mono_on (spatialIntegrable U t) (spatialIntegrable V t)
    K.measurableSet bound
  unfold monitor spatialIntegral
  exact I.trans_eq (by rw [integral_const_mul]; ring)

theorem monitor_bound (hf : RegularFields f) {T C : ℝ} (B : NearBounds f T C) :
    ∀ t ∈ Icc 0 T, 0 ≤ monitor f t ∧
      monitor f t ≤ (4*C^2*spatialIntegral (fun _ => 1) 0)*t^6 :=
  fun t ht => monitor_power (n:=3) hf (fun x hx => (B t ht x hx).2.2)

#print axioms monitor_bound
#print axioms scalar_flat_bound
#print axioms near_bounds
end EMKG.Full.Geometry.Charged.Jets.ADM
