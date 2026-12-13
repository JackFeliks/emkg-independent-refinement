import JetVariation

/-!
# Compatible first-order reduction at variable coefficients

The purely algebraic assumptions are the polarized symbol identities.
No assumption on the form or size of the equations of motion is used.
The terms left after cancellation are displayed as time derivatives of
coefficients, local stresses and nearest-neighbour coefficient differences.
-/
noncomputable section
namespace Repair.JetVariation
open Finset

structure Wave where
  β : I → V → ℝ
  A : I → V → Op
  c : I → I → V → ℝ

/-- The spatial Hessian need only match after symmetrization in the
two difference labels. Its antisymmetric part is retained in the flux. -/
structure Match (H : Coeff) (L : Wave) (X : V) : Prop where
  split : ∀ i, H.M i X = L.β i X • ContinuousLinearMap.id ℝ V + L.A i X
  skew : ∀ i u, H.K X (ContinuousLinearMap.adjoint (L.A i X) u) +
    L.A i X (H.K X u) = 0
  wave : ∀ i j u, H.K X (H.B i j X u) + L.A i X (L.A j X u) +
    (H.K X (H.B j i X u) + L.A j X (L.A i X u)) =
      L.c i j X • u + L.c j i X • u
  repair : ∀ i u, H.K X (H.C i X u) = L.c i i X • u

def reduced (H : Coeff) (L : Wave) (X P : V) (Y : I → V) : V :=
  H.K X P + ∑ i, L.A i X (Y i)

theorem shift_velocity {H : Coeff} {L : Wave} {X : V} (h : Match H L X)
    (P : V) (Y : I → V) :
    velocity H X P Y = reduced H L X P Y + ∑ i, L.β i X • Y i := by
  simp only [velocity, reduced, h.split, add_apply,
    smul_apply, ContinuousLinearMap.id_apply, sum_add_distrib]
  abel

theorem momentum_cancel {H : Coeff} {L : Wave} {X : V} (h : Match H L X)
    (i : I) (u : V) : H.K X (ContinuousLinearMap.adjoint (H.M i X) u) +
      L.A i X (H.K X u) = L.β i X • H.K X u := by
  rw [h.split, map_add, map_smulₛₗ, ContinuousLinearMap.adjoint_id,
    add_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_add, map_smul, add_assoc, h.skew, add_zero]
  rfl

private theorem sym_sum (F G : I → I → V)
    (h : ∀ i j, F i j + F j i = G i j + G j i) :
    (∑ i, ∑ j, F i j) = ∑ i, ∑ j, G i j := by
  have he := sum_congr (s₁ := univ) rfl fun i _ =>
    sum_congr (s₁ := univ) rfl fun j _ => h i j
  simp only [sum_add_distrib] at he
  rw [sum_comm (f := fun i j => F j i), sum_comm (f := fun i j => G j i)] at he
  exact (smul_right_injective V (by norm_num : (2 : ℝ) ≠ 0)) (by
    simpa only [two_smul ℝ] using he)

set_option maxHeartbeats 1400000 in
theorem principal_cancel {H : Coeff} {L : Wave} {X : V} (h : Match H L X)
    (p : I → V) (y : I → I → V) (hy : ∀ i j, y i j = y j i) :
    (∑ i, (H.K X (fluxD H X (p i) (y i) i) + L.A i X (velocity H X (p i) (y i)))) =
      (∑ i, L.β i X • reduced H L X (p i) (y i)) +
        ∑ i, ∑ j, L.c i j X • y i j := by
  have hw := sym_sum
    (fun i j => H.K X (H.B i j X (y i j)) + L.A i X (H.M j X (y i j)))
    (fun i j => L.β i X • L.A j X (y i j) + L.c i j X • y i j)
    (by
      intro i j
      rw [← hy i j, h.split i, h.split j]
      simp only [add_apply, smul_apply,
        ContinuousLinearMap.id_apply, map_add, map_smul]
      have hw := h.wave i j (y i j)
      linear_combination (norm := module) hw)
  have hp := sum_congr (s₁ := univ) rfl fun i _ => momentum_cancel h i (p i)
  simp only [fluxD, velocity, reduced, map_add, map_sum, smul_add, smul_sum,
    sum_add_distrib] at hw hp ⊢
  rw [← hp, ← add_assoc, add_assoc _ _ (∑ i, ∑ j, L.c i j X • y i j), ← hw]
  abel

variable {G : Type*}

def commD (S : Equiv.Perm G) (a : ℝ) (M : G → Op) (f : G → V) (x : G) :=
  a • ((M (S x) - M x) (f (S x)) - (M (S.symm x) - M x) (f (S.symm x)))

def commR (S : Equiv.Perm G) (a : ℝ) (M : G → Op) (f : G → V) (x : G) :=
  a • ((M (S x) - M x) (f (S x)) + (M (S.symm x) - M x) (f (S.symm x)))

theorem d_product (S : Equiv.Perm G) (a : ℝ) (M : G → Op) (f : G → V) (x : G) :
    d S a (fun b => M b (f b)) x = M x (d S a f x) + commD S a M f x := by
  simp only [d, commD, sub_apply, map_smul, map_sub]
  module

theorem r_product (S : Equiv.Perm G) (a : ℝ) (M : G → Op) (f : G → V) (x : G) :
    r S a (fun b => M b (f b)) x = M x (r S a f x) + commR S a M f x := by
  simp only [r, commR, sub_apply, map_smul, map_sub, map_add]
  module

theorem d_add_sum (S : Equiv.Perm G) (a : ℝ) (f : G → V) (g : G → I → V) (x : G) :
    d S a (fun b => f b + ∑ j, g b j) x =
      d S a f x + ∑ j, d S a (fun b => g b j) x := by
  simp only [d, smul_sub, smul_add, smul_sum, sum_sub_distrib]
  abel

theorem r_add_sum (S : Equiv.Perm G) (a : ℝ) (f : G → V) (g : G → I → V) (x : G) :
    r S a (fun b => f b + ∑ j, g b j) x =
      r S a f x + ∑ j, r S a (fun b => g b j) x := by
  simp only [r, smul_sub, smul_add, smul_sum, sum_add_distrib, sum_sub_distrib]
  abel

variable (T : I → Equiv.Perm G) (a : ℝ) (H : Coeff) (L : Wave)
  (m : G → V → ℝ) (X P : G → V)

def Commuting : Prop := ∀ i j x, T i (T j x) = T j (T i x)

theorem inv_shift (ht : Commuting T) (i j : I) (x : G) :
    (T i).symm (T j x) = T j ((T i).symm x) := by
  apply (T i).injective
  rw [Equiv.apply_symm_apply, ht i j, Equiv.apply_symm_apply]

theorem inv_inv_shift (ht : Commuting T) (i j : I) (x : G) :
    (T i).symm ((T j).symm x) = (T j).symm ((T i).symm x) := by
  apply (T j).injective
  rw [Equiv.apply_symm_apply, ← inv_shift T ht i j, Equiv.apply_symm_apply]

def dy (x : G) (i j : I) := d (T i) a (fun b => Y T a X b j) x

theorem compatible_d (ht : Commuting T) (x : G) (i j : I) :
    dy T a X x i j = dy T a X x j i := by
  simp only [dy, Y, d]
  rw [ht i j, inv_inv_shift T ht i j, inv_shift T ht i j, inv_shift T ht j i]
  module

theorem compatible_r (ht : Commuting T) (x : G) (i j : I) :
    r (T i) a (fun b => Y T a X b j) x = d (T j) a (fun b => Z T a X b i) x := by
  simp only [Z, Y, d, r]
  rw [ht i j, inv_inv_shift T ht i j, inv_shift T ht i j, inv_shift T ht j i]
  module

def W (x : G) := reduced H L (X x) (P x) (Y T a X x)

def transportOp (j : I) (x : G) : Op := L.β j (X x) • ContinuousLinearMap.id ℝ V

theorem xdot_split (h : ∀ b, Match H L (X b)) :
    xdot T a H X P = fun b => W T a H L X P b +
      ∑ j, transportOp L X j b (Y T a X b j) := by
  funext b
  simp only [xdot, W, shift_velocity (h b), transportOp, smul_apply, ContinuousLinearMap.id_apply]

theorem y_evolution (h : ∀ b, Match H L (X b)) (ht : Commuting T) (x : G) (i : I) :
    d (T i) a (xdot T a H X P) x =
      d (T i) a (W T a H L X P) x +
      (∑ j, L.β j (X x) • d (T j) a (fun b => Y T a X b i) x) +
      ∑ j, commD (T i) a (transportOp L X j) (fun b => Y T a X b j) x := by
  rw [xdot_split T a H L X P h, d_add_sum]
  have hc (j : I) : d (T i) a (fun b => Y T a X b j) x =
      d (T j) a (fun b => Y T a X b i) x := compatible_d T a X ht x i j
  simp_rw [d_product (T i) a (transportOp L X _) (fun b => Y T a X b _) x, hc]
  simp only [transportOp, smul_apply, ContinuousLinearMap.id_apply, sum_add_distrib, add_assoc]

theorem z_evolution (h : ∀ b, Match H L (X b)) (ht : Commuting T) (x : G) (i : I) :
    r (T i) a (xdot T a H X P) x =
      r (T i) a (W T a H L X P) x +
      (∑ j, L.β j (X x) • d (T j) a (fun b => Z T a X b i) x) +
      ∑ j, commR (T i) a (transportOp L X j) (fun b => Y T a X b j) x := by
  rw [xdot_split T a H L X P h, r_add_sum]
  simp_rw [r_product (T i) a (transportOp L X _) (fun b => Y T a X b _) x,
    compatible_r T a X ht x i]
  simp only [transportOp, smul_apply, ContinuousLinearMap.id_apply, sum_add_distrib, add_assoc]


def rowComm (S : Equiv.Perm G) (a : ℝ) (M : G → Op) (N : I → G → Op)
    (P : G → V) (Y : G → I → V) (x : G) : V :=
  commD S a M P x + ∑ j, commD S a (N j) (fun b => Y b j) x

theorem d_row (S : Equiv.Perm G) (a : ℝ) (M : G → Op) (N : I → G → Op)
    (P : G → V) (Y : G → I → V) (x : G) :
    d S a (fun b => M b (P b) + ∑ j, N j b (Y b j)) x =
      (M x (d S a P x) + ∑ j, N j x (d S a (fun b => Y b j) x)) +
        rowComm S a M N P Y x := by
  rw [d_add_sum, d_product S a M P]
  simp_rw [d_product S a (N _) (fun b => Y b _) x]
  simp only [rowComm, sum_add_distrib]
  abel

def xComm (x : G) (i : I) := rowComm (T i) a (fun b => H.K (X b))
  (fun j b => H.M j (X b)) P (Y T a X) x

def wComm (x : G) (i : I) := rowComm (T i) a (fun b => H.K (X b))
  (fun j b => L.A j (X b)) P (Y T a X) x

def pComm (x : G) (i : I) := rowComm (T i) a
  (fun b => ContinuousLinearMap.adjoint (H.M i (X b)))
  (fun j b => H.B i j (X b)) P (Y T a X) x

def zComm (x : G) (i : I) :=
  commR (T i) a (fun b => H.C i (X b)) (fun b => Z T a X b i) x

theorem d_velocity (x : G) (i : I) : d (T i) a (xdot T a H X P) x =
    velocity H (X x) (d (T i) a P x) (dy T a X x i) + xComm T a H X P x i :=
  d_row (T i) a (fun b => H.K (X b)) (fun j b => H.M j (X b)) P (Y T a X) x

theorem d_reduced (x : G) (i : I) : d (T i) a (W T a H L X P) x =
    reduced H L (X x) (d (T i) a P x) (dy T a X x i) + wComm T a H L X P x i :=
  d_row (T i) a (fun b => H.K (X b)) (fun j b => L.A j (X b)) P (Y T a X) x

theorem d_momentum_flux (x : G) (i : I) :
    d (T i) a (fun b => fluxD H (X b) (P b) (Y T a X b) i) x =
      fluxD H (X x) (d (T i) a P x) (dy T a X x i) i + pComm T a H X P x i :=
  d_row (T i) a (fun b => ContinuousLinearMap.adjoint (H.M i (X b)))
    (fun j b => H.B i j (X b)) P (Y T a X) x

theorem r_momentum_flux (x : G) (i : I) :
    r (T i) a (fun b => fluxR H (X b) (Z T a X b) i) x =
      H.C i (X x) (r (T i) a (fun b => Z T a X b i) x) + zComm T a H X x i :=
  r_product (T i) a (fun b => H.C i (X b)) (fun b => Z T a X b i) x

def timeCoeff (x : G) : V :=
  (fderiv ℝ H.K (X x) (xdot T a H X P x)) (P x) +
  ∑ i, (fderiv ℝ (L.A i) (X x) (xdot T a H X P x)) (Y T a X x i)

def wdot (x : G) : V :=
  timeCoeff T a H L X P x + H.K (X x) (pdot T a H m X P x) +
    ∑ i, L.A i (X x) (d (T i) a (xdot T a H X P) x)

def remainderW (x : G) : V :=
  timeCoeff T a H L X P x -
    H.K (X x) (localForce H (m x) (X x) (P x) (Y T a X x) (Z T a X x)) +
    ∑ i, (H.K (X x) (pComm T a H X P x i) - H.K (X x) (zComm T a H X x i) +
      L.A i (X x) (xComm T a H X P x i) - L.β i (X x) • wComm T a H L X P x i)

set_option maxHeartbeats 2200000 in
/-- Exact first-order wave equation on compatible differences. -/
theorem w_evolution (h : Match H L (X x)) (ht : Commuting T) :
    wdot T a H L m X P x =
      (∑ i, L.β i (X x) • d (T i) a (W T a H L X P) x) +
      (∑ i, ∑ j, L.c i j (X x) • d (T i) a (fun b => Y T a X b j) x) -
      (∑ i, L.c i i (X x) • r (T i) a (fun b => Z T a X b i) x) +
      remainderW T a H L m X P x := by
  have hw := principal_cancel h (fun i => d (T i) a P x) (dy T a X x)
    (compatible_d T a X ht x)
  simp only [sum_add_distrib] at hw
  simp only [wdot, pdot, d_momentum_flux, r_momentum_flux, d_velocity, d_reduced,
    remainderW, map_sub, map_add, map_neg, map_sum, h.repair, smul_add,
    sum_sub_distrib, sum_add_distrib]
  unfold dy at hw
  unfold dy
  linear_combination (norm := module) hw


variable (q p : ℝ → G → V) (t : ℝ)

theorem y_path (hq : ∀ b, HasDerivAt (fun s => q s b) (xdot T a H (q t) (p t) b) t)
    (x : G) (i : I) :
    HasDerivAt (fun s => Y T a (q s) x i) (d (T i) a (xdot T a H (q t) (p t)) x) t :=
  ((hq (T i x)).fun_sub (hq ((T i).symm x))).fun_const_smul a

theorem z_path (hq : ∀ b, HasDerivAt (fun s => q s b) (xdot T a H (q t) (p t) b) t)
    (x : G) (i : I) :
    HasDerivAt (fun s => Z T a (q s) x i) (r (T i) a (xdot T a H (q t) (p t)) x) t :=
  (((hq (T i x)).fun_add (hq ((T i).symm x))).fun_sub
    ((hq x).fun_const_smul (2 : ℝ))).fun_const_smul a

set_option maxHeartbeats 1200000 in
/-- The reduced derivative is forced by the Hamiltonian vector field.
Only the values and the tangents of the canonical fields at t are used. -/
theorem w_path (x : G)
    (hq : ∀ b, HasDerivAt (fun s => q s b) (xdot T a H (q t) (p t) b) t)
    (hp : HasDerivAt (fun s => p s x) (pdot T a H m (q t) (p t) x) t)
    (hk : DifferentiableAt ℝ H.K (q t x))
    (ha : ∀ i, DifferentiableAt ℝ (L.A i) (q t x)) :
    HasDerivAt (fun s => W T a H L (q s) (p s) x) (wdot T a H L m (q t) (p t) x) t := by
  have hK := (hk.hasFDerivAt.comp_hasDerivAt t (hq x)).clm_apply hp
  have hA := HasDerivAt.fun_sum (u := univ) (fun i _ =>
    ((ha i).hasFDerivAt.comp_hasDerivAt t (hq x)).clm_apply (y_path T a H q p t hq x i))
  apply (hK.fun_add hA).congr_deriv
  simp only [wdot, timeCoeff, Function.comp_apply, sum_add_distrib]
  abel

theorem w_path_reduced (x : G)
    (hq : ∀ b, HasDerivAt (fun s => q s b) (xdot T a H (q t) (p t) b) t)
    (hp : HasDerivAt (fun s => p s x) (pdot T a H m (q t) (p t) x) t)
    (hk : DifferentiableAt ℝ H.K (q t x))
    (ha : ∀ i, DifferentiableAt ℝ (L.A i) (q t x))
    (h : Match H L (q t x)) (ht : Commuting T) :
    HasDerivAt (fun s => W T a H L (q s) (p s) x)
      ((∑ i, L.β i (q t x) • d (T i) a (W T a H L (q t) (p t)) x) +
      (∑ i, ∑ j, L.c i j (q t x) • d (T i) a (fun b => Y T a (q t) b j) x) -
      (∑ i, L.c i i (q t x) • r (T i) a (fun b => Z T a (q t) b i) x) +
      remainderW T a H L m (q t) (p t) x) t := by
  exact (w_path T a H L m q p t x hq hp hk ha).congr_deriv
    (w_evolution T a H L m (q t) (p t) h ht)

theorem y_path_reduced (x : G) (i : I)
    (hq : ∀ b, HasDerivAt (fun s => q s b) (xdot T a H (q t) (p t) b) t)
    (h : ∀ b, Match H L (q t b)) (ht : Commuting T) :
    HasDerivAt (fun s => Y T a (q s) x i)
      (d (T i) a (W T a H L (q t) (p t)) x +
       (∑ j, L.β j (q t x) • d (T j) a (fun b => Y T a (q t) b i) x) +
       ∑ j, commD (T i) a (transportOp L (q t) j) (fun b => Y T a (q t) b j) x) t :=
  (y_path T a H q p t hq x i).congr_deriv (y_evolution T a H L (q t) (p t) h ht x i)

theorem z_path_reduced (x : G) (i : I)
    (hq : ∀ b, HasDerivAt (fun s => q s b) (xdot T a H (q t) (p t) b) t)
    (h : ∀ b, Match H L (q t b)) (ht : Commuting T) :
    HasDerivAt (fun s => Z T a (q s) x i)
      (r (T i) a (W T a H L (q t) (p t)) x +
       (∑ j, L.β j (q t x) • d (T j) a (fun b => Z T a (q t) b i) x) +
       ∑ j, commR (T i) a (transportOp L (q t) j) (fun b => Y T a (q t) b j) x) t :=
  (z_path T a H q p t hq x i).congr_deriv (z_evolution T a H L (q t) (p t) h ht x i)


#print axioms principal_cancel
#print axioms w_path_reduced
#print axioms y_path_reduced
#print axioms z_path_reduced
end Repair.JetVariation
