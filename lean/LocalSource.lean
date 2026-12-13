import LocalForce

/-!
# The local source of the reduced gravitational wave

The two local terms are the time derivative of the coefficients in W
and the image of the full local force under the kinetic block. This
file identifies their difference with one smooth map of the joint slots.
All spatial coefficient commutators are separate from this map.
-/
noncomputable section
namespace EMKG.Full
open Physical Relative Repair.Midpoint.Gauge
open scoped RealInnerProductSpace
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000

/-- Embedding used to take the partial derivative with respect to X. -/
def injectX : V →L[ℝ] Jet :=
  (0 : V →L[ℝ] ℝ).prod (((ContinuousLinearMap.id ℝ V).prod (0 : V →L[ℝ] Fibre)).prod 0)

def forceJet (κ e μ : ℝ) (j : Jet) : V :=
  (InnerProductSpace.toDual ℝ V).symm ((grad (density κ e μ) j).comp injectX)

theorem forceJet_pair (κ e μ : ℝ) (j : Jet) (u : V) :
    ⟪forceJet κ e μ j, u⟫ = grad (density κ e μ) j (testX u) := by
  rw [forceJet, InnerProductSpace.toDual_symm_apply]
  rfl

private def represent : (V →L[ℝ] ℝ) →L[ℝ] V :=
  (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap

private theorem restricted_gradient_order {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ENat} (F : E → ℝ) (a : E) (L : V →L[ℝ] E)
    (hF : ContDiffAt ℝ (n + 1) F a) :
    ContDiffAt ℝ n (fun x => (InnerProductSpace.toDual ℝ V).symm ((grad F x).comp L)) a := by
  have hc : ContDiffAt ℝ n (fun x => (grad F x).comp L) a :=
    (hF.fderiv_right (m := n) le_rfl).clm_comp contDiffAt_const
  have hr : ContDiff ℝ n represent := represent.contDiff
  exact hr.contDiffAt.comp a hc

theorem forceJet_order (n : WithTop ENat) (κ e μ : ℝ) (j : Jet) (hj : Domain j) :
    ContDiffAt ℝ n (forceJet κ e μ) j :=
  restricted_gradient_order _ _ injectX (smooth_order (n+1) κ e μ j hj)

private theorem local_block_order (n : WithTop ENat) (l r : V →L[ℝ] Fibre) (κ : ℝ) (X : V)
    (hd : 0 < (q X).det) (hn : 0 < N X) :
    ContDiffAt ℝ n (fun x => block l r (fibreHessian κ x)) X := by
  have hb : ContDiff ℝ n (block l r) := by apply ContinuousLinearMap.contDiff
  exact hb.contDiffAt.comp X (hessian_order n κ X hd hn)

theorem kinetic_order (n : WithTop ENat) (κ : ℝ) (X : V)
    (hd : 0 < (q X).det) (hn : 0 < N X) :
    ContDiffAt ℝ n (coeff κ).K X :=
  local_block_order n inP inP κ X hd hn

theorem mixed_order (n : WithTop ENat) (κ : ℝ) (X : V)
    (hd : 0 < (q X).det) (hn : 0 < N X) (i : I) :
    ContDiffAt ℝ n ((coeff κ).M i) X :=
  local_block_order n inP (inY i) κ X hd hn

theorem gauge_order (n : WithTop ENat) (κ : ℝ) (X : V)
    (hd : 0 < (q X).det) (hn : 0 < N X) (i : I) :
    ContDiffAt ℝ n ((wave κ).A i) X := by
  have h : ContDiffAt ℝ n (fun x : V => x) X := contDiffAt_id
  exact (mixed_order n κ X hd hn i).sub ((cd_shift h i).smul
    (contDiffAt_const (c := ContinuousLinearMap.id ℝ V)))

def jetVelocity (κ : ℝ) (g : GJet) :=
  Repair.JetVariation.velocity (coeff κ) g.1 g.2.1 g.2.2.1

def jetTimeCoeff (κ : ℝ) (g : GJet) :=
  (fderiv ℝ (coeff κ).K g.1 (jetVelocity κ g)) g.2.1 +
  ∑ i, (fderiv ℝ ((wave κ).A i) g.1 (jetVelocity κ g)) (g.2.2.1 i)

theorem jetVelocity_order (n : WithTop ENat) (κ : ℝ) (g : GJet)
    (hd : 0 < (q g.1).det) (hn : 0 < N g.1) :
    ContDiffAt ℝ n (jetVelocity κ) g := by
  have h : ContDiffAt ℝ n (fun z : GJet => z) g := contDiffAt_id
  unfold jetVelocity Repair.JetVariation.velocity
  refine (((kinetic_order n κ g.1 hd hn).comp g h.fst).clm_apply h.snd.fst).add ?_
  apply ContDiffAt.sum
  intro i _
  exact ((mixed_order n κ g.1 hd hn i).comp g h.fst).clm_apply
    (contDiffAt_pi.mp h.snd.snd.fst i)

theorem jetTimeCoeff_order (n : WithTop ENat) (κ : ℝ) (g : GJet)
    (hd : 0 < (q g.1).det) (hn : 0 < N g.1) :
    ContDiffAt ℝ n (jetTimeCoeff κ) g := by
  have h : ContDiffAt ℝ n (fun z : GJet => z) g := contDiffAt_id
  have hv := jetVelocity_order n κ g hd hn
  have hK := (kinetic_order (n+1) κ g.1 hd hn).fderiv_right (m := n) le_rfl
  unfold jetTimeCoeff
  refine (((hK.comp g h.fst).clm_apply hv).clm_apply h.snd.fst).add ?_
  apply ContDiffAt.sum
  intro i _
  have hA := (gauge_order (n+1) κ g.1 hd hn i).fderiv_right (m := n) le_rfl
  exact ((hA.comp g h.fst).clm_apply hv).clm_apply (contDiffAt_pi.mp h.snd.snd.fst i)

def localSource (κ e μ : ℝ) (j : Jet) : V :=
  jetTimeCoeff κ j.2.1 - (coeff κ).K j.2.1.1 (forceJet κ e μ j)

theorem localSource_order (n : WithTop ENat) (κ e μ : ℝ) (j : Jet) (hj : Domain j) :
    ContDiffAt ℝ n (localSource κ e μ) j := by
  have h : ContDiffAt ℝ n (fun z : Jet => z) j := contDiffAt_id
  exact ((jetTimeCoeff_order n κ j.2.1 hj.1 hj.2).comp j h.snd.fst).sub
    (((kinetic_order n κ j.2.1.1 hj.1 hj.2).comp j h.snd.fst.fst).clm_apply
      (forceJet_order n κ e μ j hj))

theorem localSource_control (κ e μ : ℝ) (S : Set Jet) (hc : IsCompact S)
    (hv : Convex ℝ S) (hs : ∀ j ∈ S, Domain j) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j ∈ S, ∀ k ∈ S,
      ‖localSource κ e μ j - localSource κ e μ k‖ ≤ C * ‖j-k‖ := by
  have H : ContDiffOn ℝ 1 (localSource κ e μ) S :=
    fun j hj => (localSource_order 1 κ e μ j (hs j hj)).contDiffWithinAt
  obtain ⟨C, hC⟩ := H.exists_lipschitzOnWith one_ne_zero hv hc
  exact ⟨C, C.coe_nonneg, fun _ hj _ hk => hC.norm_sub_le hj hk⟩

variable {G : Type*} (T : Shifts G) (h κ e μ : ℝ)

/-- The exact first two summands in Repair.JetVariation.remainderW. -/
def sourceAt (y : Phase G) (x : G) : V :=
  Repair.JetVariation.timeCoeff T (2*h)⁻¹ (coeff κ) (wave κ) y.1.1 y.1.2 x -
    (coeff κ).K (y.1.1 x) (forceAt T h κ e μ y x)

variable [Fintype G]

theorem forceJet_observed (y : Phase G) (x : G)
    (hy : Domain (slots (base h) (J T h) y x)) :
    forceJet κ e μ (slots (base h) (J T h) y x) = forceAt T h κ e μ y x := by
  apply ext_inner_right ℝ
  intro u
  rw [forceJet_pair, forceAt_pair T h κ e μ y x u hy]

theorem sourceAt_eq (y : Phase G) (x : G)
    (hy : Domain (slots (base h) (J T h) y x)) :
    sourceAt T h κ e μ y x = localSource κ e μ (slots (base h) (J T h) y x) := by
  rw [localSource, forceJet_observed T h κ e μ y x hy, slots_eq]
  rfl

private theorem slot_difference {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (L : P →L[ℝ] E) (b : E) (y z : P) :
    (b + L y) - (b + L z) = L (y-z) := by rw [add_sub_add_left_eq_sub, map_sub]

/-- The constant is chosen before the site type, grid spacing, shifts
or pair of states. Both states must lie in the same compact convex tube
in the joint slot space, including the observed spatial differences. -/
theorem uniform_localSource (κ e μ : ℝ) (S : Set Jet) (hc : IsCompact S)
    (hv : Convex ℝ S) (hs : ∀ j ∈ S, Domain j) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {G : Type} [Fintype G] (T : Shifts G) (h : ℝ) (y z : Phase G),
      (∀ x, slots (base h) (J T h) y x ∈ S) →
      (∀ x, slots (base h) (J T h) z x ∈ S) →
      (∑ x, ‖sourceAt T h κ e μ y x - sourceAt T h κ e μ z x‖ ^ 2) ≤
        C * defectSq T h (y-z) := by
  obtain ⟨C, _, hC⟩ := localSource_control κ e μ S hc hv hs
  refine ⟨C^2, sq_nonneg _, ?_⟩
  intro G _ T h y z hy hz
  unfold defectSq mass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  rw [sourceAt_eq T h κ e μ y x (hs _ (hy x)), sourceAt_eq T h κ e μ z x (hs _ (hz x)),
    ← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  have he : slots (base h) (J T h) y x - slots (base h) (J T h) z x = J T h x (y-z) :=
    slot_difference (J T h x) (base h) y z
  rw [← he]
  exact hC _ (hy x) _ (hz x)

#print axioms forceJet_order
#print axioms jetTimeCoeff_order
#print axioms localSource_order
#print axioms sourceAt_eq
#print axioms uniform_localSource
end EMKG.Full
