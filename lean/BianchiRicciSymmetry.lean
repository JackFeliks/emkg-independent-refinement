import BianchiLeviCivita

/-! Algebraic Bianchi and symmetry of the Ricci tensor of the coordinate
Levi-Civita connection. This also supplies symmetry after raising both slots. -/
noncomputable section
namespace EMKG.Full.Geometry.Subsidiary
open scoped Matrix ContDiff
set_option maxHeartbeats 1300000

theorem bianchi_first {Γ : Index → EndField} (ht : TorsionFree Γ)
    (i j k a : Index) (z : SpaceTime) :
    curvatureForm Γ i j z a k + curvatureForm Γ j k z a i + curvatureForm Γ k i z a j = 0 := by
  have dt (u v w : Index) : md u (Γ v) z a w = md u (Γ w) z a v :=
    congrArg (fun F : Field => coordD u F z) (funext fun y => ht v w y a)
  have E (l : Index) :
      Γ i z a l * Γ j z l k - Γ j z a l * Γ i z l k +
      (Γ j z a l * Γ k z l i - Γ k z a l * Γ j z l i) +
      (Γ k z a l * Γ i z l j - Γ i z a l * Γ k z l j) = 0 := by
    rw [ht j k z l,ht k i z l,ht i j z l]
    ring
  have H := Finset.sum_congr (s₁ := Finset.univ) rfl (fun l _ => E l)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const_zero] at H
  simp only [curvatureForm,Pi.sub_apply,Pi.add_apply,Pi.mul_apply,Matrix.add_apply,Matrix.sub_apply,
    Matrix.mul_apply]
  rw [dt i j k,dt j k i,dt k i j]
  linarith

theorem curvature_trace {Γ : Index → EndField} (hΓ : ∀ i, smoothEnd (Γ i))
    {g Q : EndField} (hQ : smoothEnd Q) (hc : ParallelInverse Γ Q) (inv : g*Q = 1)
    (i j : Index) (z : SpaceTime) : (curvatureForm Γ i j z).trace = 0 := by
  let R := curvatureForm Γ i j z
  have eq : R * Q z + Q z * Rᵀ = 0 := congrFun (curvature_parallel hΓ hQ hc i j) z
  have m := congrArg (fun F : Matrix Index Index ℝ => (F*g z).trace) eq
  have hL : Q z * g z = 1 := congrFun (invert_left inv) z
  have hR : g z * Q z = 1 := congrFun inv z
  change ((R * Q z + Q z * Rᵀ)*g z).trace = ((0 : Matrix Index Index ℝ)*g z).trace at m
  rw [Matrix.add_mul,Matrix.trace_add,Matrix.mul_assoc R,hL,Matrix.mul_one,
    Matrix.trace_mul_cycle,hR,Matrix.one_mul,Matrix.trace_transpose,Matrix.zero_mul,Matrix.trace_zero] at m
  change R.trace = 0
  linarith

def covariantRicci (Γ : Index → EndField) : EndField := fun z b j => ∑ s, curvatureForm Γ s j z s b

theorem covariantRicci_symmetric {Γ : Index → EndField} (hΓ : ∀ i, smoothEnd (Γ i))
    {g Q : EndField} (hQ : smoothEnd Q) (hc : ParallelInverse Γ Q) (inv : g*Q = 1)
    (ht : TorsionFree Γ) : trans (covariantRicci Γ) = covariantRicci Γ := by
  funext z b j
  have eq := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun s _ => bianchi_first ht s j b s z)
  have swap (s : Index) : curvatureForm Γ b s z s j = -curvatureForm Γ s b z s j :=
    congrArg (fun F : EndField => F z s j) (curvature_skew Γ b s)
  have tr : (∑ s, curvatureForm Γ j b z s s) = 0 := curvature_trace hΓ hQ hc inv j b z
  simp only [Finset.sum_add_distrib,Finset.sum_const_zero,swap,Finset.sum_neg_distrib,tr,add_zero] at eq
  change (∑ s, curvatureForm Γ s b z s j) = ∑ s, curvatureForm Γ s j z s b
  linarith

def mixedRicciMatrix (Γ : Index → EndField) (Q : EndField) : EndField :=
  fun z a j => mixedRicci (raisedCurvature Γ Q) a j z

theorem mixedRicci_matrix {Γ : Index → EndField} {Q : EndField} (hs : trans Q = Q) :
    mixedRicciMatrix Γ Q = Q * covariantRicci Γ := by
  funext z a j
  change (∑ s, ∑ k, curvatureForm Γ s j z s k * Q z k a) =
    ∑ k, Q z a k * ∑ s, curvatureForm Γ s j z s k
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  have s : Q z k a = Q z a k := congrArg (fun F : EndField => F z a k) hs
  rw [Finset.mul_sum,s]
  exact Finset.sum_congr rfl fun s _ => mul_comm _ _

theorem raisedRicci_symmetric {g Q : EndField} (hg : smoothEnd g) (hQ : smoothEnd Q)
    (hs : trans g = g) (inv : g*Q=1) :
    trans (mixedRicciMatrix (leviCivita g Q) Q * Q) = mixedRicciMatrix (leviCivita g Q) Q * Q := by
  have sq := symmetric_inverse hs inv
  rw [mixedRicci_matrix sq,trans_mul,trans_mul,sq,
    covariantRicci_symmetric (smooth_leviCivita hg hQ) hQ (leviCivita_inverse_parallel hg hQ hs inv)
      inv (leviCivita_torsionFree hs Q),mul_assoc]

#print axioms bianchi_first
#print axioms raisedRicci_symmetric
end EMKG.Full.Geometry.Subsidiary
