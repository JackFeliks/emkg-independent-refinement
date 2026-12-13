import WaveSpikeTest
import SpeedLimit

/-! A first-step regularity obstruction can coexist with a unique accepted
solution and geometric Picard convergence on the very same meshes. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Cauchy
open Set Filter PositiveStep
open scoped ContDiff Topology Real
set_option maxHeartbeats 6900000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
open Physical ADM ADM.Bridge SmoothLimit ConstraintContact
open EMKG.Uniform EMKG.Uniform.Series EMKG.Uniform.Torus
open Algebra Subsidiary

/-- All conclusions refer to the free selector started at the perturbed seed.
The last two fields quantify over every first endpoint, even outside the region. -/
structure RoughSelection (U : Region) (t L : ℝ) (n N : ℕ) : Prop where
  positive : 0 < N
  step : t/N ∈ Ioc 0 (spacing n)
  accepted : Accepted 1 2 1 t n N roughMagnetic N (freePath 1 2 1 t roughMagnetic (n,N))
  inside : InRegion U 1 2 1 t n N roughMagnetic (freePath 1 2 1 t roughMagnetic (n,N))
  determined : Selector.Determined (moves n) (spacing n) U 1 2 1 (t/N) N
    (freePath 1 2 1 t roughMagnetic (n,N))
  only : let x := freePath 1 2 1 t roughMagnetic (n,N)
         ∀ i < N, ∀ z, Accept 1 2 1 t n N (x i) z ↔ z = x (i+1)
  picard : let x := freePath 1 2 1 t roughMagnetic (n,N)
           ∀ i < N, Selector.PicardRate (moves n) (spacing n) 1 2 1 (t/N) (x i) (x (i+1))
  necessary : ∀ M : ℝ, 0 ≤ M → ∀ y,
    Selector.StepBounds (moves n) (spacing n) 1 M (t/N) (roughMagnetic n) y →
    1/(4*Real.sqrt (spacing n)) ≤ M
  obstruction : ∀ y, ¬ Selector.StepBounds (moves n) (spacing n) 1 L (t/N) (roughMagnetic n) y

theorem rough_selection {t : ℝ} {f : Fields} (ht : 0 < t)
    (H : BranchLimit 1 2 1 t magneticData f roughMagnetic) :
    ∃ (U : Region) (c : ℝ), 0 < c ∧ c ≤ 1 ∧ ∀ L : ℝ, 0 ≤ L →
      (∀ᶠ p in Refinement, t/(p.2:ℝ) ≤ c*spacing p.1 → RoughSelection U t L p.1 p.2) ∧
      ∀ᶠ n in atTop, ∀ᶠ N in atTop, RoughSelection U t L n N := by
  have he : (2:ℝ) ≠ 0 := by norm_num
  obtain ⟨U,_,_,_,r,hr,_,_,_,_,_,_,_,_,_,⟨a,d,run⟩,_,_,_,_,solve⟩ := H.cfl he ht
  let c := min r 1
  have hc : 0 < c := lt_min hr zero_lt_one
  have h1 : c ≤ 1 := min_le_right _ _
  refine ⟨U,c,hc,h1,?_⟩
  intro L hL
  have fine : ∀ᶠ p in Refinement, t/(p.2:ℝ) ≤ c*spacing p.1 → RoughSelection U t L p.1 p.2 := by
    unfold Refinement at solve ⊢
    filter_upwards [tendsto_fst.eventually (eventually_ge_atTop a),
      tendsto_snd.eventually (eventually_ge_atTop d), solve,
      tendsto_fst.eventually (eventually_gt_atTop 0),
      tendsto_fst.eventually (Selector.Spike.seed_fails 1 L hL)] with p hn hN gate pn fail
    intro sk
    have m := run _ hn _ hN
    have pk : 0 < t/(p.2:ℝ) := div_pos ht (by exact_mod_cast m.positive)
    have sh := (dh p.1).le
    have le : t/(p.2:ℝ) ≤ spacing p.1 := sk.trans (mul_le_of_le_one_left sh h1)
    have small : |t/(p.2:ℝ)| ≤ r*spacing p.1 := by
      rw [abs_of_pos pk]
      exact sk.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) sh)
    let x := freePath 1 2 1 t roughMagnetic p
    have ac : Accepted 1 2 1 t p.1 p.2 roughMagnetic p.2 x := (m.local_selection he).free.1
    have inside := ac.region he m.policies
    have safe := ((m.all x inside).local_test he m.policies).2
    obtain ⟨det,pic⟩ := gate small x ac
    refine ⟨m.positive,⟨pk,le⟩,ac,inside,det,?_,pic,?_,fun y => fail _ y _ le⟩
    · intro _ i hi z
      exact ⟨fun hz => det.unique i hi z (safe i hi z hz.2) hz.1,
        fun hz => by subst z; exact ac.2 i hi⟩
    · intro M hM y b
      exact Selector.Spike.necessary_size pn le hM b
  refine ⟨fine,?_⟩
  unfold Refinement at fine
  filter_upwards [fine.curry] with n good
  have lim : Tendsto (fun N : ℕ => t/(N:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [good,lim.eventually_lt_const (mul_pos hc (dh n))] with N g small
  exact g small.le

/-- Joint convergence needs no ratio restriction. The final two clauses
exhibit the coexistence on a uniform CFL range and its nonvacuity. -/
theorem rough_unique :
    Constrained 1 2 1 (magneticSlice magneticExample 1 2 1) ∧
    ∃ (T : ℝ) (f : Fields), 0 < T ∧
      (∀ j, fieldValue f (0,j) = magneticSlice magneticExample 1 2 1 j) ∧
      ∀ t ∈ Ioc 0 T, MagneticSlab t f ∧ BranchLimit 1 2 1 t magneticData f roughMagnetic ∧
        ∃ (U : Region) (c : ℝ), 0 < c ∧ c ≤ 1 ∧ ∀ L : ℝ, 0 ≤ L →
          (∀ᶠ p in Refinement, t/(p.2:ℝ) ≤ c*spacing p.1 → RoughSelection U t L p.1 p.2) ∧
          ∀ᶠ n in atTop, ∀ᶠ N in atTop, RoughSelection U t L n N := by
  obtain ⟨init,T,f,hT,eq,slabs⟩ := rough_magnetic
  refine ⟨init,T,f,hT,eq,fun t ht => ?_⟩
  obtain ⟨slab,lim,_⟩ := slabs t ht
  exact ⟨slab,lim,rough_selection ht.1 lim⟩

#print axioms rough_selection
#print axioms rough_unique
end EMKG.Full.Geometry.Charged.Jets.Cauchy
