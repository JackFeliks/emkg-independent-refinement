import Full
import JetReduction

/-!
# Local errors and the two neighbouring sites along each axis

The observations use the product norm of the full gravitational and
matter jet. The seven translations below are counted with multiplicity
even when they coincide on a small torus. All estimates are independent
of both the number of grid points and the mesh spacing.
-/

noncomputable section
namespace EMKG.Full
open Finset Relative Repair.Midpoint.Gauge Repair.JetVariation
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 100000

variable {G : Type*} [Fintype G] (T : Shifts G) (h : ℝ) (y z : Phase G) (x : G)

def localError : ℝ := ‖J T h x (y - z)‖

def nearError : ℝ := localError T h y z x +
  ∑ i, (localError T h y z (T i x) + localError T h y z ((T i).symm x))

theorem localError_nonneg : 0 ≤ localError T h y z x := norm_nonneg _

theorem nearError_nonneg : 0 ≤ nearError T h y z x :=
  add_nonneg (localError_nonneg T h y z x) (sum_nonneg fun _ _ =>
    add_nonneg (localError_nonneg _ _ _ _ _) (localError_nonneg _ _ _ _ _))

theorem local_le_near : localError T h y z x ≤ nearError T h y z x :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ =>
    add_nonneg (localError_nonneg _ _ _ _ _) (localError_nonneg _ _ _ _ _))

private theorem pair_le_near (i : I) :
    localError T h y z (T i x) + localError T h y z ((T i).symm x) ≤ nearError T h y z x :=
  (single_le_sum (f := fun j => localError T h y z (T j x) + localError T h y z ((T j).symm x))
    (fun _ _ => add_nonneg (localError_nonneg _ _ _ _ _) (localError_nonneg _ _ _ _ _))
    (mem_univ i)).trans (le_add_of_nonneg_left (localError_nonneg _ _ _ _ _))

theorem forward_le_near (i : I) : localError T h y z (T i x) ≤ nearError T h y z x :=
  (le_add_of_nonneg_right (localError_nonneg _ _ _ _ _)).trans (pair_le_near T h y z x i)

theorem backward_le_near (i : I) : localError T h y z ((T i).symm x) ≤ nearError T h y z x :=
  (le_add_of_nonneg_left (localError_nonneg _ _ _ _ _)).trans (pair_le_near T h y z x i)

private def move : Option (I × Bool) → Equiv.Perm G
  | none => Equiv.refl G
  | some (i,true) => T i
  | some (i,false) => (T i).symm

private theorem near_as_sum :
    nearError T h y z x = ∑ k, localError T h y z (move T k x) := by
  simp only [Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool, move,
    Equiv.refl_apply, nearError]

theorem nearError_sq_sum : (∑ b, nearError T h y z b ^ 2) ≤ 49 * mass (J T h) (y - z) := by
  have point (b : G) : nearError T h y z b ^ 2 ≤
      7 * ∑ k, localError T h y z (move T k b) ^ 2 := by
    rw [near_as_sum]
    simpa [I] using sum_mul_sq_le_sq_mul_sq univ (fun _ => (1 : ℝ))
      (fun k => localError T h y z (move T k b))
  calc
    _ ≤ ∑ b, 7 * ∑ k, localError T h y z (move T k b) ^ 2 :=
      sum_le_sum (fun b _ => point b)
    _ = _ := by
      rw [← mul_sum, sum_comm]
      have hmove (k : Option (I × Bool)) :
          (∑ b, localError T h y z (move T k b) ^ 2) = mass (J T h) (y - z) :=
        Equiv.sum_comp (move T k) (fun b => localError T h y z b ^ 2)
      simp_rw [hmove]
      norm_num [I, nsmul_eq_mul, ← mul_assoc]

private theorem apply_sub {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (f : A →L[ℝ] B) (a b : A) :
    f (a - b) = f a - f b := map_sub f _ _

theorem slots_sub_norm :
    ‖slots (base h) (J T h) y x - slots (base h) (J T h) z x‖ = localError T h y z x := by
  rw [localError, apply_sub (A := Phase G) (B := Jet) (J T h x) y z, slots, slots, add_sub_add_left_eq_sub]

theorem gravity_le_local :
    ‖observeG T h x y.1 - observeG T h x z.1‖ ≤ localError T h y z x := by
  rw [localError, apply_sub (A := Phase G) (B := Jet) (J T h x) y z]
  let e := J T h x y - J T h x z
  exact (norm_fst_le e.2).trans (norm_snd_le e)

theorem matter_le_local :
    ‖MatterLift.extract T h x y.2 - MatterLift.extract T h x z.2‖ ≤ localError T h y z x := by
  rw [localError, apply_sub (A := Phase G) (B := Jet) (J T h x) y z]
  let e := J T h x y - J T h x z
  exact (norm_snd_le e.2).trans (norm_snd_le e)

theorem X_le_local : ‖y.1.1 x - z.1.1 x‖ ≤ localError T h y z x :=
  (norm_fst_le (observeG T h x y.1 - observeG T h x z.1)).trans (gravity_le_local T h y z x)

theorem P_le_local : ‖y.1.2 x - z.1.2 x‖ ≤ localError T h y z x := by
  let e := observeG T h x y.1 - observeG T h x z.1
  exact (norm_fst_le e.2).trans ((norm_snd_le e).trans (gravity_le_local T h y z x))

theorem Y_le_local (i : I) :
    ‖Y T (2*h)⁻¹ y.1.1 x i - Y T (2*h)⁻¹ z.1.1 x i‖ ≤ localError T h y z x := by
  let e := observeG T h x y.1 - observeG T h x z.1
  exact (norm_le_pi_norm e.2.2.1 i).trans ((norm_fst_le e.2.2).trans
    ((norm_snd_le e.2).trans ((norm_snd_le e).trans (gravity_le_local T h y z x))))

theorem Z_le_local (i : I) :
    ‖Z T (2*h)⁻¹ y.1.1 x i - Z T (2*h)⁻¹ z.1.1 x i‖ ≤ localError T h y z x := by
  let e := observeG T h x y.1 - observeG T h x z.1
  exact (norm_le_pi_norm e.2.2.2 i).trans ((norm_snd_le e.2.2).trans
    ((norm_snd_le e.2).trans ((norm_snd_le e).trans (gravity_le_local T h y z x))))

private theorem half_pair (u v : V) (R : ℝ) (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) :
    ‖(1/2 : ℝ) • (u + v)‖ ≤ R ∧ ‖(1/2 : ℝ) • (v - u)‖ ≤ R := by
  rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  constructor
  · linarith [norm_add_le u v]
  · linarith [norm_sub_le v u]

omit [Fintype G] in
theorem edge_size (i : I) (R : ℝ)
    (hY : ‖Y T (2*h)⁻¹ y.1.1 x i‖ ≤ R) (hZ : ‖Z T (2*h)⁻¹ y.1.1 x i‖ ≤ R) :
    ‖(2*h)⁻¹ • (y.1.1 (T i x) - y.1.1 x)‖ ≤ R ∧
      ‖(2*h)⁻¹ • (y.1.1 ((T i).symm x) - y.1.1 x)‖ ≤ R := by
  have hp := half_pair _ _ R hY hZ
  simp only [Y, Z, d, r] at hp
  convert hp using 3 <;> module

theorem forward_edge_le_local (i : I) :
    ‖(2*h)⁻¹ • ((y.1.1 (T i x) - y.1.1 x) - (z.1.1 (T i x) - z.1.1 x))‖ ≤
      localError T h y z x := by
  have hp := (half_pair _ _ _ (Y_le_local T h y z x i) (Z_le_local T h y z x i)).1
  simp only [Y, Z, d, r] at hp
  convert hp using 2
  module

theorem backward_edge_le_local (i : I) :
    ‖(2*h)⁻¹ • ((y.1.1 ((T i).symm x) - y.1.1 x) -
      (z.1.1 ((T i).symm x) - z.1.1 x))‖ ≤ localError T h y z x := by
  have hp := (half_pair _ _ _ (Y_le_local T h y z x i) (Z_le_local T h y z x i)).2
  simp only [Y, Z, d, r] at hp
  convert hp using 2
  module

#print axioms nearError_sq_sum
#print axioms Y_le_local
#print axioms Z_le_local
#print axioms edge_size
#print axioms forward_edge_le_local
#print axioms backward_edge_le_local
end EMKG.Full
