import MatterCore

/-!
The symplectic identification for the full discrete phase space.
All fields and covectors use the same sum normalization as the Hamiltonian.
The result is for each finite grid, with no bound on the norm of the
inverse as the dimension changes.
-/
noncomputable section
namespace EMKG.Full
open Finset Repair.Midpoint Repair.Midpoint.Gauge
open scoped RealInnerProductSpace
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 120000

variable {G : Type} [Fintype G]

theorem omega_add_left (a b w : Phase G) : omega (a + b) w = omega a w + omega b w := by
  simp only [omega, pairing, dot, Prod.fst_add, Prod.snd_add, Pi.add_apply,
    inner_add_left, add_mul, sum_add_distrib, sum_sub_distrib]
  ring

theorem omega_smul_left (r : ℝ) (a w : Phase G) : omega (r • a) w = r * omega a w := by
  simp only [omega, pairing, dot, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
    real_inner_smul_left, smul_eq_mul, mul_assoc, ← mul_add, ← mul_sub, ← mul_sum]

private def omegaLinear : Phase G →ₗ[ℝ] Module.Dual ℝ (Phase G) where
  toFun a := {
    toFun := omega a
    map_add' := by
      intro b c
      rw [skew a, omega_add_left, skew a b, skew a c]
      ring
    map_smul' := by
      intro r b
      rw [skew a, omega_smul_left, skew a b, RingHom.id_apply, smul_eq_mul]
      ring }
  map_add' := by
    intro a b
    apply LinearMap.ext
    intro w
    exact omega_add_left a b w
  map_smul' := by
    intro r a
    apply LinearMap.ext
    intro w
    exact omega_smul_left r a w

private theorem grav_zero (v : G → Physical.V)
    (h : ∑ x, ⟪v x, v x⟫ = 0) : v = 0 := by
  funext x
  exact inner_self_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
    (fun i _ => real_inner_self_nonneg (x := v i))).mp h x (mem_univ x))

private theorem edge_zero (v : Edges G)
    (h : ∑ i, ∑ x, v i x * v i x = 0) : v = 0 := by
  funext i x
  have hi := (sum_eq_zero_iff_of_nonneg (fun j _ =>
    sum_nonneg (s := univ) (fun y _ => mul_self_nonneg (v j y)))).mp h i (mem_univ i)
  have hx := (sum_eq_zero_iff_of_nonneg
    (fun y _ => mul_self_nonneg (v i y))).mp hi x (mem_univ x)
  exact mul_self_eq_zero.mp hx

private theorem plane_zero (v : G → Plane) (h : ∑ x, dot (v x) (v x) = 0) : v = 0 := by
  have hn (i : G) : 0 ≤ dot (v i) (v i) :=
    add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  funext x
  have hx := (sum_eq_zero_iff_of_nonneg (fun i _ => hn i)).mp h x (mem_univ x)
  unfold dot at hx
  have hv := (add_eq_zero_iff_of_nonneg (mul_self_nonneg _) (mul_self_nonneg _)).mp hx
  exact Prod.ext (mul_self_eq_zero.mp hv.1) (mul_self_eq_zero.mp hv.2)

/-- Test gravity, link and charged scalar positions and momenta
independently. Each test extracts a sum of squares up to a sign. -/
theorem omega_nondegenerate (a : Phase G) (h : ∀ w, omega a w = 0) : a = 0 := by
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_))
  · apply grav_zero
    simpa [omega, pairing, dot] using h ((0, a.1.1), 0)
  · apply grav_zero
    simpa [omega, pairing, dot] using h ((a.1.2, 0), 0)
  · apply edge_zero
    simpa [omega, pairing, dot] using h (0, (0, (a.2.1.1, 0)))
  · apply plane_zero
    simpa [omega, pairing, dot] using h (0, (0, (0, a.2.1.2)))
  · apply edge_zero
    simpa [omega, pairing, dot] using h (0, ((a.2.2.1, 0), 0))
  · apply plane_zero
    have hzero (x : Plane) : dot x 0 = 0 := by simp [dot]
    simpa [omega, pairing, hzero] using h (0, ((0, a.2.2.2), 0))

private theorem omegaLinear_bijective :
    Function.Bijective (omegaLinear (G := G)) := by
  have hi : Function.Injective (omegaLinear (G := G)) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro a ha
    apply omega_nondegenerate a
    intro w
    exact congrArg (fun l : Module.Dual ℝ (Phase G) => l w) ha
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := ℝ) (V := Phase G)).symm).mp hi⟩

private def omegaEquiv : Phase G ≃ₗ[ℝ] Module.Dual ℝ (Phase G) :=
  LinearEquiv.ofBijective omegaLinear omegaLinear_bijective

/-- The inverse of the canonical map a ↦ ω(a, ·). -/
def raiseOmega : (Phase G →L[ℝ] ℝ) →L[ℝ] Phase G :=
  LinearMap.toContinuousLinearMap {
    toFun := fun p => omegaEquiv.symm p.toLinearMap
    map_add' := by
      intro p q
      exact omegaEquiv.symm.map_add p.toLinearMap q.toLinearMap
    map_smul' := by
      intro r p
      exact omegaEquiv.symm.map_smul r p.toLinearMap
  }

theorem omega_raise (p : Phase G →L[ℝ] ℝ) (w : Phase G) :
    omega (raiseOmega p) w = p w :=
  congrArg (fun l : Module.Dual ℝ (Phase G) => l w) (omegaEquiv.apply_symm_apply p.toLinearMap)

theorem raise_unique (p : Phase G →L[ℝ] ℝ) (a : Phase G)
    (h : ∀ w, omega a w = p w) : a = raiseOmega p := by
  apply omegaEquiv.injective
  apply LinearMap.ext
  intro w
  exact (h w).trans (omega_raise p w).symm

#print axioms omega_nondegenerate
#print axioms omega_raise
#print axioms raise_unique
end EMKG.Full
