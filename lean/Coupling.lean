import FullRate
import PhysicalBlocks
import JetWave

/-! Test the full canonical equation with all gravitational variations.
Matter is held fixed only during a variation. The local stress varies
with the metric, lapse, and shift, and the matter state varies in time. -/
noncomputable section
namespace EMKG.Full
open Physical Relative Repair.Midpoint.Gauge Filter Topology
open scoped RealInnerProductSpace
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 80000
variable {G : Type*} (T : Shifts G) (h κ e μ : ℝ)

def matter (y : State G) (x : G) (X : V) :=
  MatterLift.localEnergy e μ h (q X) (inv X) (vol X) (N X) (shift X)
    (MatterLift.extract T h x y)

theorem stress_regular (y : State G) (x : G) (X : V) (hd : 0 < (q X).det) :
    DifferentiableAt ℝ (matter T h e μ y x) X := by
  have a : ContDiffAt ℝ 3 (fun t : V => t) X := contDiffAt_id
  exact (MatterLift.localEnergy_contDiffAt e μ (q := fun t => q t) (inv := inv)
    (β := shift) (h := fun _ => h) (s := fun _ => MatterLift.extract T h x y)
    contDiffAt_const (cd_q a) (cd_inv a hd) (cd_vol a hd) (cd_N a)
    (cd_shift a) contDiffAt_const (Real.sqrt_pos.mpr hd)).differentiableAt (by norm_num)

variable [Fintype G]

theorem full_as_jet (hh : h ≠ 0) (he : e ≠ 0) (X P : G → V) (y : State G)
    (hg : ∀ x, 0 < (q (X x)).det ∧ 0 < N (X x)) :
    H T h κ e μ ((X,P),y) =
      Repair.JetVariation.hamiltonian T (2*h)⁻¹ (coeff κ) (matter T h e μ y) X P := by
  rw [H_eq T h κ e μ hh he]
  unfold energy Repair.JetVariation.hamiltonian
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [slots_eq]
  change gravity κ (X x) (P x) (Repair.JetVariation.Y T (2*h)⁻¹ X x)
    (Repair.JetVariation.Z T (2*h)⁻¹ X x) + matter T h e μ y x (X x) = _
  rw [gravity_density κ _ _ _ _ (hg x).1 (hg x).2]
  simp only [Repair.JetVariation.density, add_zero]

theorem line_in_chart (X U : G → V) (hg : ∀ x, 0 < (q (X x)).det ∧ 0 < N (X x)) :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ x, 0 < (q (X x + s • U x)).det ∧ 0 < N (X x + s • U x) := by
  apply eventually_all.mpr
  intro x
  have hX : ContDiffAt ℝ 3 (fun s : ℝ => X x + s • U x) 0 := by fun_prop
  have hd := (cd_det (M := fun s : ℝ => q (X x + s • U x)) (cd_q hX)).continuousAt
  exact (continuousAt_const.eventually_lt hd (by simpa using (hg x).1)).and
    (continuousAt_const.eventually_lt (cd_N hX).continuousAt (by simpa using (hg x).2))

def config (u : ℝ → Phase G) (t : ℝ) := (u t).1.1
def moment (u : ℝ → Phase G) (t : ℝ) := (u t).1.2

theorem gravitational_law (hh : h ≠ 0) (he : e ≠ 0) (u : ℝ → Phase G) (a : Phase G) (t : ℝ)
    (hu : HasDerivAt u a t) (ha : Canonical (H T h κ e μ) omega (u t) a)
    (hg : ∀ x, 0 < (q (config u t x)).det ∧ 0 < N (config u t x)) :
    Repair.JetVariation.HamiltonianAt T (2*h)⁻¹ (coeff κ)
      (matter T h e μ (u t).2) (config u) (moment u) t := by
  have dg : HasDerivAt (fun s => (u s).1) a.1 t :=
    (ContinuousLinearMap.fst ℝ (Grav G) (State G)).hasFDerivAt.comp_hasDerivAt t hu
  have dx : HasDerivAt (config u) a.1.1 t :=
    (ContinuousLinearMap.fst ℝ (G → V) (G → V)).hasFDerivAt.comp_hasDerivAt t dg
  have dp : HasDerivAt (moment u) a.1.2 t :=
    (ContinuousLinearMap.snd ℝ (G → V) (G → V)).hasFDerivAt.comp_hasDerivAt t dg
  refine ⟨fun x => (hasDerivAt_pi.mp dx x).differentiableAt,
    fun x => (hasDerivAt_pi.mp dp x).differentiableAt, ?_⟩
  intro U Q
  have heq : HasDerivAt (fun s : ℝ => H T h κ e μ
      ((fun x => config u t x + s • U x, fun x => moment u t x + s • Q x), (u t).2))
      (∑ x, (⟪a.1.1 x, Q x⟫ - ⟪a.1.2 x, U x⟫)) 0 := by
    have hc := ha ((U,Q),0)
    simpa [omega, H, pairing, dot, config, moment] using! hc
  simp only [fun x => (hasDerivAt_pi.mp dx x).deriv, fun x => (hasDerivAt_pi.mp dp x).deriv]
  apply heq.congr_of_eventuallyEq
  filter_upwards [line_in_chart (config u t) U hg] with s hs
  exact (full_as_jet T h κ e μ hh he _ _ _ hs).symm

end EMKG.Full
