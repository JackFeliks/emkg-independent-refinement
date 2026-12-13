import Coupling
import PhysicalRegular

/-!
# Physical local force in the gravitational momentum equation

Vary only X in the local density, holding P, Y, Z and all matter slots
fixed. The gradient of this scalar density represents the algebraic
force, including matter stress. A compact convex set of joint slots
then gives one Lipschitz constant for every mesh. The measured defect
contains the observed differences, so the proof never takes an operator
norm of a grid incidence.
-/
noncomputable section
namespace EMKG.Full
open Physical Relative Repair.Midpoint.Gauge Filter Topology
open scoped RealInnerProductSpace
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

variable {G : Type*} (T : Shifts G) (h κ e μ : ℝ)

/-- The X variation is embedded isometrically in the joint slot space. -/
def testX (u : V) : Jet := (0, (u, 0, 0, 0), 0)

theorem norm_testX (u : V) : ‖testX u‖ = ‖u‖ := by
  change ‖((0 : ℝ), ((u, (0 : Fibre)), (0 : MatterLift.Slots)))‖ = ‖u‖
  simp only [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg u),
    max_eq_right (norm_nonneg u)]

private theorem grad_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → ℝ) (x v : E) (hf : ContDiffAt ℝ 3 F x) :
    HasDerivAt (fun r : ℝ => F (x + r • v)) (grad F x v) 0 := by
  have hp : HasDerivAt (fun r : ℝ => x + r • v) v 0 := by
    simpa using! (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x)
  exact (hf.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hp (by simp)

theorem localForce_pair (y : State G) (x : G) (X P : V) (Y Z : I → V) (u : V)
    (hd : 0 < (q X).det) (hn : 0 < N X) :
    ⟪Repair.JetVariation.localForce (coeff κ) (matter T h e μ y x) X P Y Z, u⟫ =
      grad (density κ e μ) (h, (X, P, Y, Z), MatterLift.extract T h x y) (testX u) := by
  let s := MatterLift.extract T h x y
  let j : Jet := (h, (X, P, Y, Z), s)
  let path : ℝ → Jet := fun r => (h, (X + r • u, P, Y, Z), s)
  have hfull : HasDerivAt (fun r => density κ e μ (path r))
      (grad (density κ e μ) j (testX u)) 0 := by
    apply (grad_line _ j (testX u) (smooth κ e μ j ⟨hd, hn⟩)).congr_of_eventuallyEq
    filter_upwards with r
    change density κ e μ (path r) = density κ e μ
      (h + r • (0 : ℝ), (X + r • u, ((P, Y, Z) : Fibre) + r • (0 : Fibre)),
        s + r • (0 : MatterLift.Slots))
    simp only [path, smul_zero, add_zero]
  have ha := Repair.JetVariation.density_derivative (coeff κ) (matter T h e μ y x)
    X P u 0 Y Z 0 0 (coeff_regular κ X hd hn) (stress_regular T h e μ y x X hd)
  simp only [smul_zero, add_zero, Pi.zero_apply, inner_zero_right,
    Finset.sum_const_zero] at ha
  have hb : HasDerivAt (fun r => density κ e μ (path r))
      ⟪Repair.JetVariation.localForce (coeff κ) (matter T h e μ y x) X P Y Z, u⟫ 0 := by
    apply ha.congr_of_eventuallyEq
    filter_upwards [line_in_chart (fun _ : Unit => X) (fun _ => u) (fun _ => ⟨hd, hn⟩)]
      with r hr
    change gravity κ (X + r • u) P Y Z + matter T h e μ y x (X + r • u) = _
    rw [gravity_density κ _ _ _ _ (hr ()).1 (hr ()).2]
    simp only [Repair.JetVariation.density, add_zero]
  exact hb.unique hfull

def forceAt (y : Phase G) (x : G) : V :=
  Repair.JetVariation.localForce (coeff κ) (matter T h e μ y.2 x) (y.1.1 x) (y.1.2 x)
    (Repair.JetVariation.Y T (2*h)⁻¹ y.1.1 x) (Repair.JetVariation.Z T (2*h)⁻¹ y.1.1 x)

variable [Fintype G]

theorem forceAt_pair (y : Phase G) (x : G) (u : V)
    (hy : Domain (slots (base h) (J T h) y x)) :
    ⟪forceAt T h κ e μ y x, u⟫ =
      grad (density κ e μ) (slots (base h) (J T h) y x) (testX u) := by
  rw [slots_eq] at hy ⊢
  exact localForce_pair T h κ e μ y.2 x _ _ _ _ u hy.1 hy.2

variable {T h κ e μ} {S : Set Jet} {C : ℝ}

private theorem observation_sub {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (L : P →L[ℝ] E) (y z : P) :
    L y - L z = L (y-z) := (map_sub L y z).symm

/-- The norm on the right is the norm of the actual observation difference.
Neither the Hamiltonian equation nor a bound on the force is assumed. -/
theorem forceAt_lipschitz (ctrl : Control (density κ e μ) S C)
    (hs : ∀ j ∈ S, Domain j) (y z : Phase G) (x : G)
    (hy : slots (base h) (J T h) y x ∈ S) (hz : slots (base h) (J T h) z x ∈ S) :
    ‖forceAt T h κ e μ y x - forceAt T h κ e μ z x‖ ≤ C * ‖J T h x (y-z)‖ := by
  let w := forceAt T h κ e μ y x - forceAt T h κ e μ z x
  let A := grad (density κ e μ) (slots (base h) (J T h) y x) -
    grad (density κ e μ) (slots (base h) (J T h) z x)
  have he : ‖w‖ ^ 2 = A (testX w) := by
    rw [← real_inner_self_eq_norm_sq]
    change ⟪forceAt T h κ e μ y x - forceAt T h κ e μ z x, w⟫ = _
    rw [inner_sub_left, forceAt_pair T h κ e μ y x w (hs _ hy),
      forceAt_pair T h κ e μ z x w (hs _ hz)]
    rfl
  have ha : ‖A‖ ≤ C * ‖J T h x (y-z)‖ := by
    have eq : slots (base h) (J T h) y x - slots (base h) (J T h) z x = J T h x (y-z) := by
      unfold slots
      rw [add_sub_add_left_eq_sub]
      exact observation_sub (J T h x) y z
    rw [← eq]
    exact ctrl.lip _ hy _ hz
  have hb : ‖w‖ * ‖w‖ ≤ C * ‖J T h x (y-z)‖ * ‖w‖ := by
    rw [← sq, he]
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    refine (A.le_opNorm _).trans ?_
    rw [norm_testX]
    exact mul_le_mul_of_nonneg_right ha (norm_nonneg _)
  by_cases hw : w = 0
  · change ‖w‖ ≤ _
    rw [hw, norm_zero]
    exact mul_nonneg ctrl.nonneg (norm_nonneg _)
  · exact le_of_mul_le_mul_right hb (norm_pos_iff.mpr hw)

theorem forceAt_sum (ctrl : Control (density κ e μ) S C)
    (hs : ∀ j ∈ S, Domain j) (y z : Phase G)
    (hy : ∀ x, slots (base h) (J T h) y x ∈ S)
    (hz : ∀ x, slots (base h) (J T h) z x ∈ S) :
    (∑ x, ‖forceAt T h κ e μ y x - forceAt T h κ e μ z x‖ ^ 2) ≤
      C ^ 2 * defectSq T h (y-z) := by
  unfold defectSq mass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (forceAt_lipschitz ctrl hs y z x (hy x) (hz x)) 2

/-- The order of quantifiers makes mesh independence explicit. Both sums
can be divided by the site count without changing C. -/
theorem uniform_localForce (κ e μ : ℝ) (S : Set Jet) (hc : IsCompact S)
    (hv : Convex ℝ S) (hs : ∀ j ∈ S, Domain j) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {G : Type} [Fintype G] (T : Shifts G) (h : ℝ) (y z : Phase G),
      (∀ x, slots (base h) (J T h) y x ∈ S) →
      (∀ x, slots (base h) (J T h) z x ∈ S) →
      (∑ x, ‖forceAt T h κ e μ y x - forceAt T h κ e μ z x‖ ^ 2) ≤
        C ^ 2 * defectSq T h (y-z) := by
  obtain ⟨C, ctrl⟩ := uniform_control κ e μ S hc hv hs
  refine ⟨C, ctrl.nonneg, ?_⟩
  intro G _ T h y z hy hz
  exact forceAt_sum ctrl hs y z hy hz

#print axioms localForce_pair
#print axioms forceAt_lipschitz
#print axioms uniform_localForce
end EMKG.Full
