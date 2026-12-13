import BianchiVolume
import BianchiRicciSymmetry

/-! Symmetry of the actual Einstein tensor density and propagation with
a symmetric matter source in the zero-shift spatially constant lapse chart. -/
noncomputable section
namespace EMKG.Full.Geometry.Subsidiary
open scoped Matrix ContDiff
open Set
set_option maxHeartbeats 1300000

def tensorMatrix (P : Tensor) : EndField := fun z a b => P a b z

def UpperSym (Q : EndField) (P : Tensor) : Prop :=
  trans (tensorMatrix P * Q) = tensorMatrix P * Q

theorem upperSym_sub {Q : EndField} {P S : Tensor} (hp : UpperSym Q P) (hs : UpperSym Q S) :
    UpperSym Q (P-S) := by
  change trans ((tensorMatrix P-tensorMatrix S)*Q) = (tensorMatrix P-tensorMatrix S)*Q
  rw [sub_mul,trans_sub,hp,hs]

theorem upperSym_add {Q : EndField} {P S : Tensor} (hp : UpperSym Q P) (hs : UpperSym Q S) :
    UpperSym Q (P+S) := by
  change trans ((tensorMatrix P+tensorMatrix S)*Q) = (tensorMatrix P+tensorMatrix S)*Q
  rw [add_mul,trans_add,hp,hs]

theorem upperSym_trace {Q : EndField} (hq : trans Q = Q) (f : Field) : UpperSym Q (traceTensor f) := by
  have E (a b : Index) (z : SpaceTime) :
      (tensorMatrix (traceTensor f) * Q) z a b = f z * Q z a b := by
    change (∑ k, traceTensor f a k z * Q z k b) = _
    have val (k : Index) : traceTensor f a k z = if a=k then f z else 0 := by
      by_cases h : a=k <;> simp [traceTensor,h]
    simp_rw [val]
    simp [-Fintype.sum_option,ite_mul]
  funext z a b
  change (tensorMatrix (traceTensor f)*Q) z b a = (tensorMatrix (traceTensor f)*Q) z a b
  rw [E,E,show Q z b a = Q z a b from congrArg (fun F : EndField => F z a b) hq]

theorem upperSym_einstein {g Q : EndField} (hg : smoothEnd g) (hQ : smoothEnd Q)
    (hs : trans g = g) (inv : g*Q = 1) : UpperSym Q (einsteinOf g Q) :=
  upperSym_sub (raisedRicci_symmetric hg hQ hs inv) (upperSym_trace (symmetric_inverse hs inv) _)

theorem upperSym_covariant {Q T : EndField} (hQ : trans Q = Q) (hs : trans T = T) :
    UpperSym Q (tensorOf (Q*T)) := by
  change trans ((Q*T)*Q) = (Q*T)*Q
  rw [trans_mul,trans_mul,hQ,hs,mul_assoc]

theorem residualDensity_symmetric {g Q : EndField} (hg : smoothEnd g) (hQ : smoothEnd Q)
    (hs : trans g = g) (inv : g*Q = 1) {M : Tensor} (hM : UpperSym Q M) (z : SpaceTime) (a b : Index) :
    residualDensity g Q M a b z = residualDensity g Q M b a z := by
  apply congrArg (lorentzVolume g z * ·)
  exact congrArg (fun F : EndField => F z b a) (upperSym_sub (upperSym_einstein hg hQ hs inv) hM)

def coupleStress (c : ℝ) (T : Tensor) : Tensor := fun a b z => c * T a b z

theorem upperSym_couple {Q : EndField} {T : Tensor} (h : UpperSym Q T) (c : ℝ) :
    UpperSym Q (coupleStress c T) := by
  have E (a b : Index) (z : SpaceTime) : (tensorMatrix (coupleStress c T) * Q) z a b =
      c * (tensorMatrix T * Q) z a b := by
    change (∑ k, (c*T a k z)*Q z k b) = c * ∑ k, T a k z*Q z k b
    simp only [Finset.mul_sum,mul_assoc]
  funext z a b
  change (tensorMatrix (coupleStress c T)*Q) z b a = (tensorMatrix (coupleStress c T)*Q) z a b
  rw [E,E]
  exact congrArg (c * ·) (congrArg (fun F : EndField => F z a b) h)

theorem divMixed_couple (Γ : Index → EndField) (c : ℝ) {T : Tensor}
    (ht : ∀ a b, Differentiable ℝ (T a b)) (j : Index) (z : SpaceTime) :
    divMixed Γ (coupleStress c T) j z = c * divMixed Γ T j z := by
  have p (a : Index) : coordD a (coupleStress c T a j) z = c * coordD a (T a j) z := by
    unfold coupleStress
    rw [coordD_product (differentiable_const c) (ht a j)]
    simp [coordD_fderiv a (differentiable_const c)]
  simp only [divMixed,mixedD,p,Finset.mul_sum,mul_add,mul_sub,coupleStress]
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  ring

/-- All input hypotheses of the propagation theorem, other than matter,
are collected here as explicit conditions on a fixed chart. -/
structure RegularSliceChart (N : ℝ → ℝ) (q : SpaceTime → Matrix Axis Axis ℝ)
    (g Q : EndField) (τ : ℝ) : Prop where
  chart : tensorOf g = metric N q
  smoothMetric : smoothEnd g
  smoothInverse : smoothEnd Q
  symmetric : trans g = g
  inverse : g*Q = 1
  determinant : ∀ z, (g z).det < 0
  lapse : Differentiable ℝ N
  spatial : ∀ x i j, Differentiable ℝ (fun s => q (s,x) i j)
  positive : ∀ t ∈ Icc 0 τ, 0 < N t
  nondegenerate : ∀ t ∈ Icc 0 τ, ∀ x, (q (t,x)).det ≠ 0

/-- From symmetric conserved physical stress T, the six spatial equations
and the four initial constraints, deduce all four normal equations. -/
theorem stress_normal_propagation {N q g Q τ} (h : RegularSliceChart N q g Q τ)
    {T : Tensor} (ht : ∀ a b, Differentiable ℝ (T a b)) (hs : UpperSym Q T) (c : ℝ)
    (matter : ∀ t ∈ Icc 0 τ, ∀ x j, divMixed (leviCivita g Q) T j (t,x) = 0)
    (spatial : ∀ t ∈ Icc 0 τ, ∀ x i j, residualDensity g Q (coupleStress c T) (some i) (some j) (t,x) = 0)
    (initial : normalZero (residualDensity g Q (coupleStress c T)) 0) :
    ∀ t ∈ Icc 0 τ, normalZero (residualDensity g Q (coupleStress c T)) t := by
  apply geometric_normal_propagation N q h.chart h.smoothMetric h.smoothInverse h.symmetric h.inverse
    h.determinant (fun a b => (differentiable_const c).mul (ht a b)) τ h.lapse h.spatial h.positive
    h.nondegenerate (residualDensity_symmetric h.smoothMetric h.smoothInverse h.symmetric h.inverse
      (upperSym_couple hs c)) _ spatial initial
  intro t tmem x j
  change divMixed (leviCivita g Q) (coupleStress c T) j (t,x) = 0
  rw [divMixed_couple _ _ ht,matter t tmem,mul_zero]

/-- Recover all sixteen mixed Einstein equations from the propagated
normal row, the spatial block, invertibility and positivity of the volume. -/
theorem fullEinstein_of_normal {N q g Q τ} (h : RegularSliceChart N q g Q τ)
    {T : Tensor} (hs : UpperSym Q T) (c : ℝ) (t : ℝ)
    (spatial : ∀ x i j, residualDensity g Q (coupleStress c T) (some i) (some j) (t,x) = 0)
    (normal : normalZero (residualDensity g Q (coupleStress c T)) t) :
    ∀ x a b, einsteinOf g Q a b (t,x) = c*T a b (t,x) := by
  let M := coupleStress c T
  have sym := residualDensity_symmetric h.smoothMetric h.smoothInverse h.symmetric h.inverse
    (upperSym_couple hs c)
  have zero (x : Spatial) (a b : Index) : residualDensity g Q M a b (t,x) = 0 := by
    cases a with
    | none => exact normal x b
    | some i =>
      cases b with
      | none => exact (sym (t,x) (some i) none).trans (normal x (some i))
      | some j => exact spatial x i j
  intro x a b
  have eq := congrFun (mixed_raisedDensity h.inverse (lorentzVolume g) (einsteinOf g Q-M) a b) (t,x)
  change (∑ k, residualDensity g Q M a k (t,x)*g (t,x) k b) =
    lorentzVolume g (t,x) * (einsteinOf g Q a b (t,x)-c*T a b (t,x)) at eq
  simp only [zero,zero_mul,Finset.sum_const_zero] at eq
  have vol := Real.sqrt_pos.mpr (neg_pos.mpr (h.determinant (t,x)))
  exact sub_eq_zero.mp ((mul_eq_zero.mp eq.symm).resolve_left vol.ne')

#print axioms fullEinstein_of_normal
#print axioms upperSym_einstein
#print axioms stress_normal_propagation
end EMKG.Full.Geometry.Subsidiary
