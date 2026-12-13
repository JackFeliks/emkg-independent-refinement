import Physical
import MatterLift
import Relative

/-! A single finite-dimensional smooth function of the mesh coordinate and the
local gravitational and matter observations. The same compact tube and
constant work simultaneously for all grids whose observations lie in it.
The Hamiltonian and canonical pairing use the same sum normalization. -/
noncomputable section
namespace EMKG.Full
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 70000
open Physical Relative Repair.Midpoint.Gauge
open scoped RealInnerProductSpace
abbrev Jet := ℝ × GJet × MatterLift.Slots
abbrev Grav (ι : Type*) := (ι → V) × (ι → V)
abbrev Phase (ι : Type*) := Grav ι × State ι

def density (κ e μ : ℝ) (j : Jet) : ℝ :=
  let X := j.2.1.1
  gravity κ X j.2.1.2.1 j.2.1.2.2.1 j.2.1.2.2.2 +
    MatterLift.localEnergy e μ j.1 (q X) (inv X) (vol X) (N X) (shift X) j.2.2

def Domain (j : Jet) : Prop := 0 < (q j.2.1.1).det ∧ 0 < N j.2.1.1

variable {n : WithTop ENat}

theorem smooth_comp {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (κ e μ : ℝ) (g : A → GJet) (m : A → MatterLift.Slots) (h : A → ℝ) (z : A)
    (hg : ContDiffAt ℝ n g z) (hm : ContDiffAt ℝ n m z) (hh : ContDiffAt ℝ n h z)
    (hd : 0 < (q (g z).1).det) (hn : 0 < N (g z).1) :
    ContDiffAt ℝ n (fun t => density κ e μ (h t, g t, m t)) z := by
  have a := hg.fst
  exact (gravity_contDiffAt κ a hg.snd.fst hg.snd.snd.fst hg.snd.snd.snd hd hn).add
    (MatterLift.localEnergy_contDiffAt e μ (q := fun t => q (g t).1)
      (inv := fun t => inv (g t).1) (β := fun t => shift (g t).1)
      hh (cd_q a) (cd_inv a hd) (cd_vol a hd) (cd_N a) (cd_shift a) hm
      (Real.sqrt_pos.mpr hd))

private theorem onProd {G M : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup M] [NormedSpace ℝ M] (F : ℝ × G × M → ℝ) (j : ℝ × G × M)
    (test : ∀ {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
      (g : A → G) (m : A → M) (h : A → ℝ) (z : A),
      ContDiffAt ℝ n g z → ContDiffAt ℝ n m z → ContDiffAt ℝ n h z →
      (h z, g z, m z) = j → ContDiffAt ℝ n (fun t => F (h t, g t, m t)) z) :
    ContDiffAt ℝ n F j := by
  have H : ContDiffAt ℝ n (fun t : ℝ × G × M => t) j := contDiffAt_id
  exact test (fun t => t.2.1) (fun t => t.2.2) Prod.fst j H.snd.fst H.snd.snd H.fst rfl

theorem smooth_order (n : WithTop ENat) (κ e μ : ℝ) (j : Jet) (hj : Domain j) :
    ContDiffAt ℝ n (density κ e μ) j := by
  apply onProd
  intro A _ _ g m h z hg hm hh he
  subst j
  exact smooth_comp κ e μ g m h z hg hm hh hj.1 hj.2

theorem smooth (κ e μ : ℝ) (j : Jet) (hj : Domain j) :
    ContDiffAt ℝ 3 (density κ e μ) j := smooth_order 3 κ e μ j hj

theorem uniform_control (κ e μ : ℝ) (S : Set Jet) (hc : IsCompact S)
    (hv : Convex ℝ S) (hs : ∀ j ∈ S, Domain j) :
    ∃ C : ℝ, Control (density κ e μ) S C :=
  compact_control _ S hc hv fun j h => smooth κ e μ j (hs j h)

variable {ι : Type*}

def observeG (T : Shifts ι) (h : ℝ) (x : ι) : Grav ι →ₗ[ℝ] GJet where
  toFun g := (g.1 x, g.2 x,
    fun i => (2*h)⁻¹ • (g.1 (T i x) - g.1 ((T i).symm x)),
    fun i => (2*h)⁻¹ • (g.1 (T i x) + g.1 ((T i).symm x) - (2 : ℝ) • g.1 x))
  map_add' u v := by
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_)) <;> funext i <;>
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply] <;> module
  map_smul' c u := by
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_)) <;> funext i <;>
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply] <;> module

def base (h : ℝ) : Jet := (h,0,0)

def bounded {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ A]
    (u : A →ₗ[ℝ] B) : A →L[ℝ] B := u.toContinuousLinearMap

variable [Fintype ι]
def J (T : Shifts ι) (h : ℝ) (x : ι) : Phase ι →L[ℝ] Jet :=
  bounded
    ((0 : Phase ι →ₗ[ℝ] ℝ).prod (((observeG T h x).comp (LinearMap.fst ℝ _ _)).prod
      ((MatterLift.extract T h x).comp (LinearMap.snd ℝ _ _))))

theorem slots_eq (T : Shifts ι) (h : ℝ) (y : Phase ι) (x : ι) :
    slots (base h) (J T h) y x = (h, observeG T h x y.1, MatterLift.extract T h x y.2) := by
  change (h+(0:ℝ), (0:GJet) + observeG T h x y.1, (0:MatterLift.Slots) + MatterLift.extract T h x y.2) = _
  rw [add_zero, zero_add, zero_add]

def background (T : Shifts ι) (h κ μ : ℝ) (g : Grav ι) : Background ι where
  q x := q (g.1 x)
  inv x := inv (g.1 x)
  volume x := vol (g.1 x)
  lapse x := N (g.1 x)
  shift x := shift (g.1 x)
  mass := μ
  vacuum := ∑ x, gravity κ (g.1 x) (g.2 x) (observeG T h x g).2.2.1 (observeG T h x g).2.2.2
  weight := 1

def H (T : Shifts ι) (h κ e μ : ℝ) (y : Phase ι) : ℝ :=
  hamiltonian T h e (background T h κ μ y.1) y.2

theorem H_eq (T : Shifts ι) (h κ e μ : ℝ) (hh : h ≠ 0) (he : e ≠ 0) :
    H T h κ e μ = energy (density κ e μ) (base h) (J T h) := by
  funext y
  unfold H hamiltonian energy
  simp only [slots_eq, density, Finset.sum_add_distrib]
  rw [show (background T h κ μ y.1).weight = 1 from rfl, one_mul]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  exact (MatterLift.localEnergy_eq T h e (background T h κ μ y.1) y.2 x hh he).symm

def omega (a w : Phase ι) : ℝ :=
  (∑ x, (⟪a.1.1 x, w.1.2 x⟫ - ⟪a.1.2 x, w.1.1 x⟫)) + pairing a.2 w.2

theorem skew (a w : Phase ι) : omega a w = -omega w a := by
  have hg (x : ι) : ⟪a.1.1 x, w.1.2 x⟫ - ⟪a.1.2 x, w.1.1 x⟫ =
      -(⟪w.1.1 x, a.1.2 x⟫ - ⟪w.1.2 x, a.1.1 x⟫) := by
    rw [real_inner_comm (a.1.1 x), real_inner_comm (a.1.2 x)]
    ring
  have hm (x : ι) : dot (a.2.1.2 x) (w.2.2.2 x) - dot (a.2.2.2 x) (w.2.1.2 x) =
      -(dot (w.2.1.2 x) (a.2.2.2 x) - dot (w.2.2.2 x) (a.2.1.2 x)) := by
    unfold dot
    ring
  simp only [omega, pairing, hg, hm, Finset.sum_neg_distrib, mul_comm]
  ring
end EMKG.Full
