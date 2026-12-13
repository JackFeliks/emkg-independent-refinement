import HomExist
import ChooseCenter

/-! Exact selection at every node of the evolution from constant data.
Only the initial data are assumed constant. A one-site comparison step
is built anew at each node, then identified with any accepted full step. -/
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
open Algebra
variable {κ e μ T : ℝ} {b f : Fields} {seed : Seed}

/-- The regularity bound is proved for every accepted trajectory. The
alternative endpoint in the final equivalence has no symmetry hypotheses. -/
theorem BranchLimit.homogeneous_exact (H : BranchLimit κ e μ T b f seed)
    (hk : κ ≠ 0) (he : e ≠ 0) (ht : 0 < T)
    (init : ∀ n i j, site (seed n) i = site (seed n) j) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ p in Refinement, ∀ x,
      Accepted κ e μ T p.1 p.2 seed p.2 x →
      (∀ i ≤ p.2, ∀ j l, site (x i) j = site (x i) l) ∧
      (∀ i < p.2, Selector.StepBounds (moves p.1) (spacing p.1) κ B (T/p.2) (x i) (x (i+1))) ∧
      (∀ i < p.2, ∀ z, Accept κ e μ T p.1 p.2 (x i) z ↔ z = x (i+1)) := by
  obtain ⟨U,C,L,D,_,_,_,hp,hq,_,_,_,_,⟨a,d,run⟩,_⟩ := H
  obtain ⟨B,hB,speed⟩ := homogeneous_steps U κ e μ he
  obtain ⟨γ,hγ,advance⟩ := homogeneous_next U κ e μ he
  obtain ⟨η,δ,hη,hδ,eq⟩ := Selector.one_sided_unique U κ e μ B hk he hB hp hq
  obtain ⟨a₀,d₀,cut⟩ := grid_cutoffs ht hη (lt_min hδ hγ)
  refine ⟨B,hB,?_⟩
  unfold Refinement
  filter_upwards [tendsto_fst.eventually (eventually_ge_atTop (max a a₀)),
    tendsto_snd.eventually (eventually_ge_atTop (max d d₀))] with p hn hN
  obtain ⟨ha,ha₀⟩ := max_le_iff.mp (show max a a₀ ≤ p.1 from hn)
  obtain ⟨hd,hd₀⟩ := max_le_iff.mp (show max d d₀ ≤ p.2 from hN)
  obtain ⟨sh,_,pk,sk,_⟩ := cut p.1 ha₀ p.2 hd₀
  obtain ⟨sd,sg⟩ := le_min_iff.mp sk
  have hh := dh p.1
  have mesh := run p.1 ha p.2 hd
  intro x ac
  have tr := mesh.all x (ac.region he mesh.policies)
  have guard := (tr.local_test he mesh.policies).2
  have unique := eq (moves p.1) (spacing p.1) (T/p.2)
  have same (i : ℕ) (hi : i ≤ p.2) : ∀ j l, site (x i) j = site (x i) l := by
    induction i with
    | zero =>
      rw [ac.1]
      exact init p.1
    | succ i ih =>
      have sx := ih (Nat.le_of_succ_le hi)
      obtain ⟨v,sv,hv,up⟩ := advance p.1 (T/p.2) ⟨pk.le,sg⟩ (x i) sx (guard i hi)
      have hi' := Nat.le_of_succ_le hi
      have bd := (speed p.1 _ _ _ pk.le (tr.inside _ hi') hv sx sv up).2
      have sameStep := unique (x i) (x (i+1)) v ((abs_of_pos hh).le.trans sh) hh.ne'
        pk.le sd (moves_commute p.1) (tr.inside _ hi') (tr.inside _ hi) hv (tr.update i hi) up bd
      rw [sameStep]
      exact sv
  have regular (i : ℕ) (hi : i < p.2) :=
    (speed p.1 _ _ _ pk.le (tr.inside _ hi.le) (tr.inside _ hi)
      (same i hi.le) (same _ hi) (tr.update i hi)).2
  refine ⟨same,regular,?_⟩
  intro i hi z
  constructor
  · intro az
    exact unique (x i) z (x (i+1)) ((abs_of_pos hh).le.trans sh) hh.ne' pk.le sd
      (moves_commute p.1) (tr.inside _ hi.le) (guard i hi z az.2) (tr.inside _ hi) az.1
      (tr.update i hi) (regular i hi)
  · rintro rfl
    exact ac.2 i hi

/-- An accepted prefix, however short, agrees pointwise with the
unrestricted minimum-jump policy through the last computed node. -/
theorem BranchLimit.homogeneous_prefix (H : BranchLimit κ e μ T b f seed)
    (hk : κ ≠ 0) (he : e ≠ 0) (ht : 0 < T)
    (init : ∀ n i j, site (seed n) i = site (seed n) j) :
    ∀ᶠ p in Refinement, Accepted κ e μ T p.1 p.2 seed p.2 (freePath κ e μ T seed p) ∧
      ∀ m ≤ p.2, ∀ x, Accepted κ e μ T p.1 p.2 seed m x →
        ∀ i ≤ m, x i = freePath κ e μ T seed p i := by
  obtain ⟨_,_,all⟩ := H.homogeneous_exact hk he ht init
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,⟨a,d,run⟩,_⟩ := H
  unfold Refinement at *
  filter_upwards [all,tendsto_fst.eventually (eventually_ge_atTop a),
    tendsto_snd.eventually (eventually_ge_atTop d)] with p exactStep hn hN
  have ac := ((run p.1 hn p.2 hN).policies.free_run he).1
  have unique := (exactStep (freePath κ e μ T seed p) ac).2.2
  refine ⟨ac,?_⟩
  intro m hm x ax i hi
  induction i with
  | zero => exact ax.1.trans ac.1.symm
  | succ i ih =>
    apply (unique i (lt_of_lt_of_le hi hm) _).mp
    rw [← ih (Nat.le_of_succ_le hi)]
    exact ax.2 i hi

/-- The nonzero-energy example needs no correction and no a priori
regularity bound on the numerical steps, including competing roots. -/
theorem center_exact :
    Constrained 3 1 (1/2) centerData ∧
    (∀ z, normalMatterEnergy 1 (1/2) (initial centerData) z = 1/2) ∧
    ∃ (T : ℝ) (f : Fields), 0 < T ∧
      (∀ j, fieldValue f (0,j) = centerData j) ∧
      (∀ n, samplePhase f n 0 = centerSeed n) ∧
      ∀ t ∈ Ioc 0 T, Joined 3 1 (1/2) t (initial centerData) f ∧
        BranchLimit 3 1 (1/2) t (initial centerData) f centerSeed ∧
        SelectedLimit 3 1 (1/2) t (initial centerData) f centerSeed ∧
        ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ p in Refinement, ∀ x,
          Accepted 3 1 (1/2) t p.1 p.2 centerSeed p.2 x →
          (∀ i ≤ p.2, ∀ j l, site (x i) j = site (x i) l) ∧
          (∀ i < p.2, Selector.StepBounds (moves p.1) (spacing p.1) 3 B (t/p.2) (x i) (x (i+1))) ∧
          (∀ i < p.2, ∀ z, Accept 3 1 (1/2) t p.1 p.2 (x i) z ↔ z = x (i+1)) := by
  obtain ⟨c,E,T,f,ht,eq,sam,go⟩ := center_limit
  refine ⟨c,E,T,f,ht,eq,sam,?_⟩
  intro t h
  obtain ⟨joined,branch,selected⟩ := go t h
  exact ⟨joined,branch,selected,
    branch.homogeneous_exact (by norm_num) one_ne_zero h.1 (fun _ _ _ => rfl)⟩

#print axioms BranchLimit.homogeneous_exact
#print axioms BranchLimit.homogeneous_prefix
#print axioms center_exact
end EMKG.Full.Geometry.Charged.Jets.Cauchy
