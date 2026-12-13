import Mathlib

/-!
# Canonical variation of the nonlinear gravitational jet Hamiltonian

Use orthonormal coordinates for the ten gravitational slots (in particular
the off-diagonal symmetric tensor entries carry the square-root-of-two
factor). Coefficients need only be differentiable at the sampled states.
The matter configuration is held fixed during this variation and can be
different at each site. No spatial derivative of a gravitational variable
is permitted inside the matter density.

All pairings and the Hamiltonian use sums. The last theorem supplies the
corresponding mean convention with the same canonical rates.
-/

noncomputable section
namespace Repair.JetVariation
open scoped RealInnerProductSpace
open Finset

abbrev V := EuclideanSpace ℝ (Fin 10)
abbrev I := Fin 3
abbrev Op := V →L[ℝ] V

/-- M is the sum of shift transport and the residual gauge map.
C is the diagonal complementary Hessian. -/
structure Coeff where
  K : V → Op
  M : I → V → Op
  B : I → I → V → Op
  C : I → V → Op

structure Regular (H : Coeff) (X : V) : Prop where
  dK : DifferentiableAt ℝ H.K X
  dM : ∀ i, DifferentiableAt ℝ (H.M i) X
  dB : ∀ i j, DifferentiableAt ℝ (H.B i j) X
  dC : ∀ i, DifferentiableAt ℝ (H.C i) X
  symK : ContinuousLinearMap.adjoint (H.K X) = H.K X
  symB : ∀ i j, ContinuousLinearMap.adjoint (H.B i j X) = H.B j i X
  symC : ∀ i, ContinuousLinearMap.adjoint (H.C i X) = H.C i X

def density (H : Coeff) (m : V → ℝ) (X P : V) (Y Z : I → V) : ℝ :=
  ⟪P, H.K X P⟫ / 2 + (∑ i, ⟪P, H.M i X (Y i)⟫) +
    (∑ i, ∑ j, ⟪Y i, H.B i j X (Y j)⟫) / 2 +
    (∑ i, ⟪Z i, H.C i X (Z i)⟫) / 2 + m X

/-- Algebraic coefficient stress, with the two jet arguments fixed. -/
def stress (L : V → Op) (X p y : V) : V :=
  (InnerProductSpace.toDual ℝ V).symm
    ((innerSL ℝ p).comp (((ContinuousLinearMap.apply ℝ V) y).comp (fderiv ℝ L X)))

theorem stress_pair (L : V → Op) (X p y u : V) :
    ⟪stress L X p y, u⟫ = ⟪p, (fderiv ℝ L X u) y⟫ := by
  rw [stress, InnerProductSpace.toDual_symm_apply]
  rfl

def localForce (H : Coeff) (m : V → ℝ) (X P : V) (Y Z : I → V) : V :=
  (1 / 2 : ℝ) • stress H.K X P P + (∑ i, stress (H.M i) X P (Y i)) +
    (1 / 2 : ℝ) • (∑ i, ∑ j, stress (H.B i j) X (Y i) (Y j)) +
    (1 / 2 : ℝ) • (∑ i, stress (H.C i) X (Z i) (Z i)) +
    (InnerProductSpace.toDual ℝ V).symm (fderiv ℝ m X)

def velocity (H : Coeff) (X P : V) (Y : I → V) : V :=
  H.K X P + ∑ i, H.M i X (Y i)

def fluxD (H : Coeff) (X P : V) (Y : I → V) (i : I) : V :=
  (ContinuousLinearMap.adjoint (H.M i X)) P + ∑ j, H.B i j X (Y j)

def fluxR (H : Coeff) (X : V) (Z : I → V) (i : I) : V := H.C i X (Z i)

theorem line_derivative (x u : V) : HasDerivAt (fun t : ℝ => x + t • u) u 0 := by
  simpa only [one_smul, zero_add] using
    (hasDerivAt_const (0 : ℝ) x).fun_add ((hasDerivAt_id' (0 : ℝ)).smul_const u)

theorem block_derivative (L : V → Op) (X u p q y z : V)
    (h : DifferentiableAt ℝ L X) :
    HasDerivAt (fun t : ℝ => ⟪p + t • q, L (X + t • u) (y + t • z)⟫)
      (⟪stress L X p y, u⟫ + ⟪L X y, q⟫ +
        ⟪(ContinuousLinearMap.adjoint (L X)) p, z⟫) 0 := by
  have hL := h.hasFDerivAt.comp_hasDerivAt_of_eq 0 (line_derivative X u) (by simp)
  have ht := (line_derivative p q).inner ℝ (hL.clm_apply (line_derivative y z))
  apply ht.congr_deriv
  simp only [Function.comp_apply, zero_smul, add_zero, inner_add_right, stress_pair,
    ContinuousLinearMap.adjoint_inner_left]
  rw [real_inner_comm q (L X y)]
  ring

set_option maxHeartbeats 1400000 in
theorem density_derivative (H : Coeff) (m : V → ℝ) (X P u q : V)
    (Y Z y z : I → V) (h : Regular H X) (hm : DifferentiableAt ℝ m X) :
    HasDerivAt (fun t : ℝ => density H m (X + t • u) (P + t • q)
      (fun i => Y i + t • y i) (fun i => Z i + t • z i))
      (⟪localForce H m X P Y Z, u⟫ + ⟪velocity H X P Y, q⟫ +
        (∑ i, ⟪fluxD H X P Y i, y i⟫) + ∑ i, ⟪fluxR H X Z i, z i⟫) 0 := by
  have hK := (block_derivative H.K X u P q P q h.dK).div_const 2
  have hM := HasDerivAt.fun_sum (u := univ) (fun i _ =>
    block_derivative (H.M i) X u P q (Y i) (y i) (h.dM i))
  have hB := (HasDerivAt.fun_sum (u := univ) (fun i _ =>
    HasDerivAt.fun_sum (u := univ) (fun j _ =>
    block_derivative (H.B i j) X u (Y i) (y i) (Y j) (y j) (h.dB i j)))).div_const 2
  have hC := (HasDerivAt.fun_sum (u := univ) (fun i _ =>
    block_derivative (H.C i) X u (Z i) (z i) (Z i) (z i) (h.dC i))).div_const 2
  have h₀ := hm.hasFDerivAt.comp_hasDerivAt_of_eq 0 (line_derivative X u) (by simp)
  apply ((((hK.fun_add hM).fun_add hB).fun_add hC).fun_add h₀).congr_deriv
  have swap : (∑ i, ∑ j, ⟪H.B j i X (Y i), y j⟫) =
      ∑ i, ∑ j, ⟪H.B i j X (Y j), y i⟫ := sum_comm
  simp only [localForce, velocity, fluxD, fluxR, inner_add_left, sum_inner,
    real_inner_smul_left, InnerProductSpace.toDual_symm_apply, h.symK, h.symB,
    h.symC, sum_add_distrib, swap]
  ring

variable {G : Type*}

def d (T : Equiv.Perm G) (a : ℝ) (f : G → V) (x : G) := a • (f (T x) - f (T.symm x))
def r (T : Equiv.Perm G) (a : ℝ) (f : G → V) (x : G) :=
  a • (f (T x) + f (T.symm x) - (2 : ℝ) • f x)

theorem d_line (T : Equiv.Perm G) (a : ℝ) (X U : G → V) (t : ℝ) (x : G) :
    d T a (fun b => X b + t • U b) x = d T a X x + t • d T a U x := by
  unfold d
  module

theorem r_line (T : Equiv.Perm G) (a : ℝ) (X U : G → V) (t : ℝ) (x : G) :
    r T a (fun b => X b + t • U b) x = r T a X x + t • r T a U x := by
  unfold r
  module

variable [Fintype G]

theorem d_adjoint (T : Equiv.Perm G) (a : ℝ) (f u : G → V) :
    (∑ x, ⟪f x, d T a u x⟫) = -∑ x, ⟪d T a f x, u x⟫ := by
  have h₁ := Equiv.sum_comp T (fun x => ⟪f (T.symm x), u x⟫)
  have h₂ := Equiv.sum_comp T.symm (fun x => ⟪f (T x), u x⟫)
  simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply] at h₁ h₂
  simp only [d, real_inner_smul_left, real_inner_smul_right, inner_sub_left,
    inner_sub_right, ← mul_sum, sum_sub_distrib, h₁, h₂]
  ring

theorem r_adjoint (T : Equiv.Perm G) (a : ℝ) (f u : G → V) :
    (∑ x, ⟪f x, r T a u x⟫) = ∑ x, ⟪r T a f x, u x⟫ := by
  have h₁ := Equiv.sum_comp T (fun x => ⟪f (T.symm x), u x⟫)
  have h₂ := Equiv.sum_comp T.symm (fun x => ⟪f (T x), u x⟫)
  simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply] at h₁ h₂
  simp only [r, real_inner_smul_left, real_inner_smul_right, inner_sub_left,
    inner_sub_right, inner_add_left, inner_add_right, ← mul_sum, sum_sub_distrib,
    sum_add_distrib, h₁, h₂]
  ring

variable (T : I → Equiv.Perm G) (a : ℝ) (H : Coeff)
  (m : G → V → ℝ) (X P : G → V)

def Y (x : G) (i : I) := d (T i) a X x
def Z (x : G) (i : I) := r (T i) a X x

def hamiltonian : ℝ :=
  ∑ x, density H (m x) (X x) (P x) (Y T a X x) (Z T a X x)

def xdot (x : G) := velocity H (X x) (P x) (Y T a X x)

def pdot (x : G) :=
  -localForce H (m x) (X x) (P x) (Y T a X x) (Z T a X x) +
    (∑ i, d (T i) a (fun b => fluxD H (X b) (P b) (Y T a X b) i) x) -
    ∑ i, r (T i) a (fun b => fluxR H (X b) (Z T a X b) i) x

set_option maxHeartbeats 1300000 in
/-- On every finite periodic mesh, simultaneously vary the configuration
and momentum in arbitrary directions. The derivative determines both rates
by the canonical pairing, with the complementary force entering negatively. -/
theorem hamiltonian_variation (U Q : G → V)
    (h : ∀ x, Regular H (X x)) (hm : ∀ x, DifferentiableAt ℝ (m x) (X x)) :
    HasDerivAt (fun t : ℝ => hamiltonian T a H m
      (fun x => X x + t • U x) (fun x => P x + t • Q x))
      (∑ x, (⟪xdot T a H X P x, Q x⟫ - ⟪pdot T a H m X P x, U x⟫)) 0 := by
  have ht := HasDerivAt.fun_sum (u := univ) (fun x _ =>
    density_derivative H (m x) (X x) (P x) (U x) (Q x)
      (Y T a X x) (Z T a X x) (Y T a U x) (Z T a U x) (h x) (hm x))
  unfold hamiltonian
  have sy (t : ℝ) (x : G) : Y T a (fun b => X b + t • U b) x =
      fun i => Y T a X x i + t • Y T a U x i := funext fun i => d_line (T i) a X U t x
  have sz (t : ℝ) (x : G) : Z T a (fun b => X b + t • U b) x =
      fun i => Z T a X x i + t • Z T a U x i := funext fun i => r_line (T i) a X U t x
  simp only [sy, sz]
  apply ht.congr_deriv
  have hd (f : G → I → V) :
      (∑ x, ∑ i, ⟪f x i, Y T a U x i⟫) =
        -(∑ x, ∑ i, ⟪d (T i) a (fun b => f b i) x, U x⟫) := by
    rw [sum_comm, sum_comm (f := fun x i => ⟪d (T i) a (fun b => f b i) x, U x⟫)]
    simp only [Y, d_adjoint, sum_neg_distrib]
  have hr (f : G → I → V) :
      (∑ x, ∑ i, ⟪f x i, Z T a U x i⟫) =
        ∑ x, ∑ i, ⟪r (T i) a (fun b => f b i) x, U x⟫ := by
    rw [sum_comm, sum_comm (f := fun x i => ⟪r (T i) a (fun b => f b i) x, U x⟫)]
    simp only [Z, r_adjoint]
  simp only [xdot, pdot, inner_sub_left, inner_add_left, inner_neg_left, sum_inner,
    sum_add_distrib, sum_sub_distrib, sum_neg_distrib]
  rw [hd (fun x => fluxD H (X x) (P x) (Y T a X x)),
      hr (fun x => fluxR H (X x) (Z T a X x))]
  ring

theorem mean_variation (U Q : G → V)
    (h : ∀ x, Regular H (X x)) (hm : ∀ x, DifferentiableAt ℝ (m x) (X x)) :
    HasDerivAt (fun t : ℝ => hamiltonian T a H m
      (fun x => X x + t • U x) (fun x => P x + t • Q x) / Fintype.card G)
      ((∑ x, (⟪xdot T a H X P x, Q x⟫ - ⟪pdot T a H m X P x, U x⟫)) /
        Fintype.card G) 0 :=
  (hamiltonian_variation T a H m X P U Q h hm).div_const _

#print axioms density_derivative
#print axioms hamiltonian_variation
#print axioms mean_variation

end Repair.JetVariation
