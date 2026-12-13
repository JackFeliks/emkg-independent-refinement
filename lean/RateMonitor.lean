import ConstraintClosure

/-! The leading possible time derivative of the primary momentum monitor.
The n-th gravitational rates occur alone once all preceding ones vanish.
The argument uses smooth differentiation, with no analyticity required of
the integrated monitor. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Set ConstraintContact
open scoped ContDiff
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {b f : Fields} {T : ℝ}

private theorem primaries_flat (h : ChargedEndpoint b f T) (n : ℕ)
    (G : GeometricFlat 1 2 1 f n) : PrimaryFlat f (n+1) :=
  (finite_primary one_ne_zero (by norm_num) h.ht h.hf h.hp h.law h.G n).mpr
    ⟨fun x => (h.init x).2,G⟩

private theorem next_rate (h : ChargedEndpoint b f T) (n : ℕ) (P : PrimaryFlat f (n+1))
    {u v : Scalar} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (Q : ModDriver 1 2 1 f u (fun z => (-1:ℝ) * v z)) (x : Spatial) :
    D (n+1) u (0,x) = - D n v (0,x) := by
  obtain ⟨r,R,B⟩ := Q
  have zr := R.zero_of (asZ (πN_smooth h.hf) P.1) (fun i => asZ (πB_smooth h.hf i) (P.2 i))
  have E : ∀ t ∈ Ioo 0 T, ∀ y : Spatial, dt u (t,y) + v (t,y) = r (t,y) := by
    intro t ht y
    have I : Instant 1 2 1 f t :=
      instant_of_law (by norm_num) h.hf h.hp h.law h.G t (Ioo_subset_Icc_self ht)
    rw [B t I y]
    ring
  have K := contact_of_open ((smooth_dt hu).add hv) (Linked.left zr) h.ht E
    (n+1) n (Nat.lt_succ_self n) x
  rw [D_add_scalar (smooth_dt hu) hv,zr.flat n (Nat.lt_succ_self n) x] at K
  exact eq_neg_of_add_eq_zero_left K

theorem nth_primary (h : ChargedEndpoint b f T) (n : ℕ)
    (G : GeometricFlat 1 2 1 f n) (x : Spatial) :
    D (n+1) (πN f) (0,x) = - D n (H 1 2 1 f) (0,x) ∧
    ∀ i, D (n+1) (πB f i) (0,x) = - D n (M 1 2 f i) (0,x) :=
  ⟨next_rate h n (primaries_flat h n G) (πN_smooth h.hf) (H_smooth 1 2 1 h.hf)
    (lapse_mod_driver one_ne_zero h.hf) x,
   fun i => next_rate h n (primaries_flat h n G) (πB_smooth h.hf i) (M_smooth 1 2 h.hf i)
    (shift_mod_driver one_ne_zero h.hf i) x⟩

theorem nth_even (h : ChargedEndpoint b f T) (n : ℕ) (G : GeometricFlat 1 2 1 f n) :
    iteratedDeriv (2*(n+1)) (monitor f) 0 =
      spatialIntegral (fun z => ((2*(n+1)).choose (n+1) : ℝ) *
        squares (D n (H 1 2 1 f)) (fun i => D n (M 1 2 f i)) z) 0 := by
  refine (monitor_even h.hf (n+1) (primaries_flat h n G)).trans ?_
  apply integral_slice
  intro x
  simp only [jetPower,squares,(nth_primary h n G x).1,(nth_primary h n G x).2,neg_mul_neg]

theorem sixth (h : ChargedEndpoint b f T) (G : GeometricFlat 1 2 1 f 2) :
    iteratedDeriv 6 (monitor f) 0 =
      spatialIntegral (fun z => 20 * squares (D 2 (H 1 2 1 f))
        (fun i => D 2 (M 1 2 f i)) z) 0 := by
  refine (nth_even h 2 G).trans ?_
  have c : Nat.choose (2*(2+1)) (2+1) = 20 := by decide
  rw [c]
  norm_num

private theorem square_below {u : Scalar} (hu : ContDiff ℝ ∞ u) {n : ℕ}
    (h : Flat n u) (k : ℕ) (hk : k < 2*n) (x : Spatial) :
    D k (fun z => u z * u z) (0,x) = 0 := by
  have C : ContDiffAt ℝ (↑k) (fun t : ℝ => u (t,x)) 0 :=
    (contDiff_infty.mp hu k).comp (contDiff_id.prodMk contDiff_const) |>.contDiffAt
  rw [← congrFun (scalar_iterated (hu.mul hu) k x) 0]
  change iteratedDeriv k ((fun t : ℝ => u (t,x)) * (fun t : ℝ => u (t,x))) 0 = _
  rw [iteratedDeriv_mul C C]
  simp only [scalar_iterated hu]
  apply Finset.sum_eq_zero
  intro i hi
  by_cases H : i < n
  · rw [h i H x,mul_zero,zero_mul]
  · rw [h (k-i) (by omega) x,mul_zero]

theorem monitor_below (h : ChargedEndpoint b f T) (n : ℕ) (G : GeometricFlat 1 2 1 f n)
    (k : ℕ) (hk : k < 2*(n+1)) : iteratedDeriv k (monitor f) 0 = 0 := by
  have K := primaries_flat h n G
  have P := πN_smooth h.hf
  have Q := πB_smooth h.hf
  have A := P.mul P
  have B (i : Axis) := (Q i).mul (Q i)
  rw [monitor,spatialIntegral_iterated (squares_smooth P Q)]
  apply integral_zero_slice
  intro x
  unfold squares
  rw [D_add_scalar ((A.add (B 0)).add (B 1)) (B 2),
    D_add_scalar (A.add (B 0)) (B 1),D_add_scalar A (B 0)]
  simp only [square_below P K.1 k hk x,square_below (Q 0) (K.2 0) k hk x,
    square_below (Q 1) (K.2 1) k hk x,square_below (Q 2) (K.2 2) k hk x,add_zero]

#print axioms nth_primary
#print axioms nth_even
#print axioms sixth
#print axioms monitor_below
end EMKG.Full.Geometry.Charged.Jets.ADM
