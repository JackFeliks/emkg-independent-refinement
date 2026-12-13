import ContinuumBase

/-! Adjoint of the single-orientation observation. Each direction is a
permutation, so every incidence can be transferred to the cotangent
field without a boundary term. No commutation of directions is used. -/
noncomputable section
namespace EMKG.Full
open Physical Finset Repair.Midpoint Repair.Midpoint.Gauge
open scoped RealInnerProductSpace
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 120000

variable {G : Type} [Fintype G]

private theorem centered_pair (U : Shifts G) (a : ℝ) (f : G → Axis → V) (v : G → V) :
    (∑ x, ∑ i, ⟪f x i, a • (v (U i x) - v ((U i).symm x))⟫) =
      ∑ x, ∑ i, ⟪a • (f ((U i).symm x) i - f (U i x) i), v x⟫ := by
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have hd := Repair.JetVariation.d_adjoint (U i) a (fun x => f x i) v
  rw [← sum_neg_distrib] at hd
  simpa only [Repair.JetVariation.d, ← inner_neg_left, ← smul_neg, neg_sub] using hd

private theorem complementary_pair (U : Shifts G) (a : ℝ) (f : G → Axis → V) (v : G → V) :
    (∑ x, ∑ i, ⟪f x i, a • (v (U i x) + v ((U i).symm x) - (2 : ℝ) • v x)⟫) =
      ∑ x, ∑ i, ⟪a • (f ((U i).symm x) i + f (U i x) i - (2 : ℝ) • f x i), v x⟫ := by
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  refine (Repair.JetVariation.r_adjoint (U i) a (fun x => f x i) v).trans ?_
  refine sum_congr rfl fun x _ => ?_
  unfold Repair.JetVariation.r
  rw [add_comm (f (U i x) i)]

private theorem scalar_diff_pair (S : Equiv.Perm G) (s : ℝ) (f v : G → ℝ) :
    (∑ x, f x * ((v (S x) - v x) / s)) =
      ∑ x, adjDiff S s f x * v x := by
  have move : (∑ x, f x * v (S x)) = ∑ x, f (S.symm x) * v x := by
    simpa using Equiv.sum_comp S (fun x => f (S.symm x) * v x)
  have div (r : ℝ) : s⁻¹ * r = r / s := by ring
  simp only [adjDiff, smul_eq_mul, div, mul_div_assoc', div_mul_eq_mul_div, mul_sub,
    sub_mul, ← sum_div, sum_sub_distrib, move]

private theorem plane_diff_pair (S : Equiv.Perm G) (s : ℝ) (f v : G → Plane) :
    (∑ x, dot (f x) (s⁻¹ • (v (S x) - v x))) =
      ∑ x, dot (adjDiff S s f x) (v x) := by
  have hx := scalar_diff_pair S s (fun x => (f x).1) (fun x => (v x).1)
  have hy := scalar_diff_pair S s (fun x => (f x).2) (fun x => (v x).2)
  have div (r : ℝ) : s⁻¹ * r = r / s := by ring
  simpa only [adjDiff, dot, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
    smul_eq_mul, div, sum_add_distrib] using congrArg₂ (· + ·) hx hy

private theorem translate_pair (U : Shifts G) (f : G → Axis → Plane) (v : G → Plane) :
    (∑ x, ∑ i, dot (f x i) (v (U i x))) =
      ∑ x, ∑ i, dot (f ((U i).symm x) i) (v x) := by
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simpa using Equiv.sum_comp (U i) (fun x => dot (f ((U i).symm x) i) (v x))

private theorem gradient_pair (U : Shifts G) (s : ℝ) (f : G → Axis → Plane) (v : G → Plane) :
    (∑ x, ∑ i, dot (f x i) (s⁻¹ • (v (U i x) - v x))) =
      ∑ x, ∑ i, dot (adjDiff (U i) s (fun z => f z i) x) (v x) := by
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun i _ => plane_diff_pair (U i) s (fun z => f z i) v

private theorem edge_pair (T : Shifts G) (σ : Bool) (f : G → Axis → ℝ) (v : Edges G) :
    (∑ x, ∑ i, f x i * edge T σ v i x) =
      ∑ i, ∑ x, f (outTail T σ i x) i * v i x := by
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  cases σ with
  | true => rfl
  | false =>
    simpa only [outTail, edge, Bool.false_eq_true, if_false, Equiv.apply_symm_apply] using
      Equiv.sum_comp (T i).symm (fun x => f (T i x) i * v i x)

private theorem curl_swap (a b : Axis → Axis → ℝ) :
    (∑ i, ∑ j, a i j * (b i j - b j i)) =
      ∑ j, ∑ i, (a i j - a j i) * b i j := by
  simp only [mul_sub, sub_mul, sum_sub_distrib]
  rw [sum_comm (f := fun i j => a i j * b i j)]

private theorem curl_pair (T : Shifts G) (h : ℝ) (σ : Bool)
    (f : G → Axis → Axis → ℝ) (v : Edges G) :
    (∑ x, ∑ i, ∑ j, f x i j * rawCurl T h σ v i j x) =
      ∑ j, ∑ x, (∑ i, adjDiff (turn T σ i) (step h σ)
        (fun z => f z i j - f z j i) (outTail T σ j x)) * v j x := by
  let d (x : G) (i j : Axis) :=
    (edge T σ v j (turn T σ i x) - edge T σ v j x) / step h σ
  have hs (x : G) : (∑ i, ∑ j, f x i j * rawCurl T h σ v i j x) =
      ∑ j, ∑ i, (f x i j - f x j i) * d x i j := curl_swap (f x) (d x)
  let c (x : G) (j : Axis) := ∑ i, adjDiff (turn T σ i) (step h σ)
    (fun z => f z i j - f z j i) x
  refine Eq.trans ?_ (edge_pair T σ c v)
  simp only [hs, c, sum_mul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun i _ => scalar_diff_pair (turn T σ i) (step h σ)
    (fun z => f z i j - f z j i) (edge T σ v j)


private theorem dot_add (a b c : Plane) : dot (a + b) c = dot a c + dot b c := by
  simp only [dot, Prod.fst_add, Prod.snd_add]
  ring

private theorem dot_neg (a b : Plane) : dot (-a) b = -dot a b := by
  simp only [dot, Prod.fst_neg, Prod.snd_neg]
  ring

private theorem dot_sum (a : Axis → Plane) (b : Plane) :
    dot (∑ i, a i) b = ∑ i, dot (a i) b := by
  simp only [dot, Prod.fst_sum, Prod.snd_sum, sum_mul, sum_add_distrib]

/-- The oriented scatter is the canonical vector associated with the
pullback of an arbitrary observation covector. The identity also holds
for a vanishing step under totalized division. -/
theorem scatter_pair (T : Shifts G) (h : ℝ) (σ : Bool) (g : G → OJet) (u : Phase G) :
    (∑ x, odot (g x) (oObs T h σ x u)) = omega (fromSites (scatter T h σ g)) u := by
  simp only [odot, oObs, observeG, LinearMap.coe_mk, AddHom.coe_mk, MatterLift.signed,
    omega, pairing, fromSites, scatter, inner_neg_left, inner_add_left, sum_inner,
    dot_neg, dot_add, dot_sum, neg_mul, sub_neg_eq_add, add_mul, sum_neg_distrib,
    sum_add_distrib]
  rw [centered_pair (turn T σ) (2 * step h σ)⁻¹ (fun x => (g x).1.2.2.1) u.1.1,
    complementary_pair (turn T σ) (2 * step h σ)⁻¹ (fun x => (g x).1.2.2.2) u.1.1,
    edge_pair T σ (fun x => (g x).2.2.1.1) u.2.1.1,
    edge_pair T σ (fun x => (g x).2.2.1.2) u.2.2.1,
    translate_pair (turn T σ) (fun x => (g x).2.2.2.1.1) u.2.1.2,
    gradient_pair (turn T σ) (step h σ) (fun x => (g x).2.2.2.1.2) u.2.1.2,
    curl_pair T h σ (fun x => (g x).2.2.2.2) u.2.1.1]
  ring

#print axioms scatter_pair
end EMKG.Full
