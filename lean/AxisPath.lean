import PathScale
import EdgeStep
import OrbitEdges
import ChooseLimit

/-! Uniform bounds for the complete evolution with at least one translation
symmetry at the initial node. The chart, bound, and cutoffs precede every
mesh, seed and algebraic root. The competing root is unrestricted inside
the chart. -/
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
variable {κ e μ T : ℝ} {b f : Fields}
open Algebra
variable {U : Region} {C L D : ℝ} {n N : ℕ} {seed : Seed}

open Selector
open Repair.Midpoint (mid)

structure ExactRun (U : Region) (κ e μ T B : ℝ) (a : Fin 3)
    (n N : ℕ) (u : Phase (Grid n)) (x : ℕ → Phase (Grid n)) : Prop where
  start : x 0 = u
  inside : ∀ i ≤ N, Inside (moves n) (spacing n) U (x i)
  symmetric : ∀ i ≤ N, AxisInvariant a (x i)
  steps : ∀ i < N, StepBounds (moves n) (spacing n) κ B (T/N) (x i) (x (i+1))
  determined : Determined (moves n) (spacing n) U κ e μ (T/N) N x
  only : ∀ i < N, ∀ z, Accept κ e μ T n N (x i) z ↔ z = x (i+1)

theorem axis_path {A : ℝ} (hk : κ ≠ 0) (he : e ≠ 0) (ht : 0 < T)
    (hp : ∀ Y ∈ U.chart, (Physical.q Y).PosDef) (hq : ∀ Y ∈ U.chart, Timelike Y)
    (E : EdgeChoiceRate U κ e μ T A f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ n₀ N₀ : ℕ, ∀ n ≥ n₀, ∀ N ≥ N₀, ∀ a : Fin 3, ∀ u : Phase (Grid n),
    AxisInvariant a u →
    observedRms (moves n) (spacing n) (u - samplePhase f n 0) ≤ A*(spacing n)^2 →
    ∃ x, ExactRun U κ e μ T B a n N u x := by
  obtain ⟨η,δ,D,ρ,L,C,hη,hδ,hD,hr,hL,hC,solve⟩ := edge_choice_common E he
  obtain ⟨B,hB,step⟩ := hamiltonian_step U κ e μ (C+4*π*D) he (by positivity)
  obtain ⟨γ,ε,hγ,hε,uniq⟩ := one_sided_paths U κ e μ B hk he hB hp hq
  obtain ⟨r,s,cut⟩ := grid_cutoffs ht (lt_min hη hγ) (lt_min hδ hε)
  obtain ⟨p,q,guard⟩ := guard_steps D L ρ T hL hr ht
  obtain ⟨m,hm⟩ := eventually_atTop.1
    ((pointDiameter_zero (D/2)).eventually_lt_const (show 0 < ρ/2 by positivity))
  refine ⟨B,hB,max m (max r p),max s q,?_⟩
  intro n hn N hN a u hu start
  obtain ⟨mn,rn,pn⟩ := (show m ≤ n ∧ r ≤ n ∧ p ≤ n by simpa only [max_le_iff] using hn)
  obtain ⟨sn,qn⟩ := max_le_iff.mp hN
  obtain ⟨sh,_,pk,sk,time⟩ := cut n rn N sn
  have hh := dh n
  have short := sh.trans (min_le_left _ _)
  have kt := sk.trans (min_le_left _ _)
  obtain ⟨v,buf,inc,edge,⟨w,iw,uw,sw,_⟩,common⟩ := solve n N _ u short pk kt time.le start
  have clear := (hm n mn).le
  have init : BufferAt U (moves n) (spacing n) u (ρ/2) := by
    have cl := common w iw N le_rfl uw sw 0 (Nat.zero_le _)
    rw [iw] at cl
    exact edge_clearance clear (buf 0 (Nat.zero_le _)) cl
  have prior (l : ℝ) (hl : l ∈ Ioc (0:ℝ) 1) (x : ℕ → Phase (Grid n)) (ix : x 0 = u)
      (sx : ∀ i ≤ N, Inside (moves n) (spacing n) U (x i))
      (ux : ∀ i < N, Update (moves n) (spacing n) κ e μ (l*(T/N)) (x i) (x (i+1)))
      (i : ℕ) (hi : i ≤ N) : BufferAt U (moves n) (spacing n) (x i) (ρ/2) := by
    have kl : l*(T/N) ≤ T/N := mul_le_of_le_one_left pk.le hl.2
    have tl := (mul_le_mul_of_nonneg_left kl (Nat.cast_nonneg N)).trans time.le
    obtain ⟨_,bf,_,_,_,cl⟩ := solve n N _ u short (mul_pos hl.1 pk) (kl.trans kt) tl start
    exact edge_clearance clear (bf i hi) (cl x ix N le_rfl ux sx i hi)
  obtain ⟨x,ini,ins,sy,run⟩ :=
    symmetric_run U κ e μ (T/N) he a N u hu (by positivity : 0 < ρ/2) init prior
  have close := common x ini N le_rfl run ins
  have bd (i : ℕ) (hi : i < N) : StepBounds (moves n) (spacing n) κ B (T/N) (x i) (x (i+1)) := by
    apply step _ _ _ _ _ hh pk.le (ins i hi.le) (ins _ hi) (run i hi)
    have h := orbit_edges a hD (axis_mid a (sy i hi.le) (sy _ hi))
      (observed_mid (close i hi.le) (close _ hi)) (edge i hi)
    rw [show mid (x (i+1)) (x i) = mid (x i) (x (i+1)) by unfold mid; rw [add_comm]]
    exact h
  have det := uniq _ _ _ N x ((abs_of_pos hh).le.trans (sh.trans (min_le_right _ _)))
    hh.ne' pk.le (sk.trans (min_le_right _ _)) (moves_commute n) ins run bd
  refine ⟨x,ini,ins,sy,bd,det,?_⟩
  intro i hi z
  have g := guard n pn N qn U _ _ _ _ (buf i hi.le) (inc i hi) (close i hi.le) (close _ hi)
  exact ⟨fun hz => det.unique i hi z (g.2 z hz.2) hz.1,
    fun hz => hz.symm ▸ (show Accept κ e μ T n N (x i) (x (i+1)) from ⟨run i hi,g.1⟩)⟩

#print axioms axis_path
end EMKG.Full.Geometry.Charged.Jets.Cauchy
