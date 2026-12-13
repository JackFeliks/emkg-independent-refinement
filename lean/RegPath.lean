import RegRefSpec
import RegGain
import RegJointBase
import RegSampleSlope

/-! Regularity is obtained by a strict bootstrap on the actual midpoints
of scaled trajectories. The cutoffs are fixed before either grid is chosen. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Cauchy
open Set Filter PositiveStep Selector
open scoped ContDiff Topology Real
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
open Physical ADM ADM.Bridge SmoothLimit ConstraintContact
open EMKG.Uniform EMKG.Uniform.Series EMKG.Uniform.Torus
open Repair.Midpoint (mid)
open Repair.ProductWords (axis)
variable {κ e μ T A F : ℝ} {b f : Fields}
open Algebra
variable {U : Region} {C L D : ℝ} {n N : ℕ} {seed : Seed}

def ComparedRun (U : Region) (κ e μ T B R D P : ℝ) (f : Fields) (n N : ℕ) (u : Phase (Grid n))
    (x v : ℕ → Phase (Grid n)) : Prop :=
  RegularRun U κ e μ T B n N u x ∧
  (∀ i ≤ N, EdgeRegular (moves n) (spacing n) (P+1) (x i)) ∧
  (∀ i ≤ N, SampleSlope n R P (T/N) (x i) (samplePhase f n (i*(T/N)))) ∧
  (∀ i ≤ N, observedRms (moves n) (spacing n) (x i - v i) ≤ D*(spacing n)^2) ∧
  (∀ i ≤ N, EdgeError n R (x i) (v i)) ∧
  (∀ i ≤ N, SlopeControl n R (x i) (v i)) ∧
  ∀ i < N, SlopeControl n R (mid (x (i+1)) (x i)) (mid (v (i+1)) (v i))

theorem regular_path_full (hk : κ ≠ 0) (he : e ≠ 0) (ht : 0 < T) (hF : 0 ≤ F)
    (hp : ∀ Y ∈ U.chart, (Physical.q Y).PosDef) (hq : ∀ Y ∈ U.chart, Timelike Y)
    (E : RegRefRate U κ e μ T A f) :
    ∃ B R D P : ℝ, 0 ≤ B ∧ 0 ≤ R ∧ 0 ≤ D ∧ 0 ≤ P ∧ ∃ n₀ N₀ : ℕ, ∀ n ≥ n₀, ∀ N ≥ N₀,
    ∀ u : Phase (Grid n), (∀ i, observedRms (moves n) (spacing n) (translate (axis (n+1) i)
      (u - samplePhase f n 0) - (u - samplePhase f n 0)) ≤ F * spacing n ^ 3) →
    observedRms (moves n) (spacing n) (u - samplePhase f n 0) ≤ A*(spacing n)^2 →
    ∃ x v, ComparedRun U κ e μ T B R D P f n N u x v := by
  obtain ⟨η,δ,D,ρ,L,C,P,hη,hδ,hD,hr,hL,hC,hP,solve⟩ := E
  let M := C+P+2
  have pos : 0 ≤ M := by unfold M; positivity
  obtain ⟨γ,ε,R,hγ,hε,hR,cubic⟩ :=
    cubic_evolution U κ e μ T M L P D (F+2*P) hk he hp hq pos hL hP hD (by positivity)
  obtain ⟨B,hB,step⟩ := hamiltonian_step U κ e μ M he pos
  obtain ⟨ξ,ζ,hξ,hζ,uniq⟩ := one_sided_paths U κ e μ B hk he hB hp hq
  obtain ⟨r,s,cut⟩ := grid_cutoffs ht (lt_min hη (lt_min hγ hξ)) (lt_min hδ (lt_min hε hζ))
  obtain ⟨p,q,guard⟩ := guard_steps D L ρ T hL hr ht
  obtain ⟨m,ready⟩ := eventually_atTop.1
    (((pointDiameter_zero (D/2)).eventually_lt_const (show 0 < ρ/2 by positivity)).and
      ((edges_of_cubic (F+2*P)).and (edges_of_cubic R)))
  refine ⟨B,R,D,P,hB,hR,hD,hP,max m (max r p),max s q,?_⟩
  intro n hn N hN u shift start
  obtain ⟨mn,rn,pn⟩ := (show m ≤ n ∧ r ≤ n ∧ p ≤ n by simpa only [max_le_iff] using hn)
  obtain ⟨sn,qn⟩ := max_le_iff.mp hN
  obtain ⟨sh,_,pk,sk,time⟩ := cut n rn N sn
  obtain ⟨short,hg,hx⟩ := (show spacing n ≤ η ∧ spacing n ≤ γ ∧ spacing n ≤ ξ by
    simpa only [le_min_iff] using sh)
  obtain ⟨kt,ke,kz⟩ := (show T/N ≤ δ ∧ T/N ≤ ε ∧ T/N ≤ ζ by simpa only [le_min_iff] using sk)
  have hh : 0 < spacing n := Repair.ProductWords.step_pos _
  obtain ⟨clear,first,improve⟩ := ready n mn
  obtain ⟨v,buf,inc,edge,ve,sl,proj,mix,res,⟨w,iw,uw,sw,_⟩,common⟩ :=
    solve n N _ u short pk kt time.le start
  have initial : BufferAt U (moves n) (spacing n) u (ρ/2) := by
    have cl := common w iw N le_rfl uw sw 0 (Nat.zero_le _)
    rw [iw] at cl
    exact edge_clearance clear.le (buf 0 (Nat.zero_le _)) cl
  have ie : EdgeRegular (moves n) (spacing n) (C+P+1) u :=
    EdgeRegular.weaken hh.le (by linarith only [hC] : P+1 ≤ C+P+1) (first (seed_transfer shift proj) (ve 0 (Nat.zero_le _)))
  have gain (l : ℝ) (hl : l ∈ Ioc (0:ℝ) 1) (x : ℕ → Phase (Grid n)) (ix : x 0 = u)
      (sx : ∀ i ≤ N, Inside (moves n) (spacing n) U (x i))
      (cap : ∀ i < N, EdgeRegular (moves n) (spacing n) M (mid (x (i+1)) (x i)))
      (ux : ∀ i < N, Update (moves n) (spacing n) κ e μ (l*(T/N)) (x i) (x (i+1))) :
      (∀ i ≤ N, BufferAt U (moves n) (spacing n) (x i) (ρ/2)) ∧
      ∀ i < N, EdgeRegular (moves n) (spacing n) (C+P+1) (mid (x (i+1)) (x i)) := by
    have kl : l*(T/N) ≤ T/N := mul_le_of_le_one_left pk.le hl.2
    have tl := (mul_le_mul_of_nonneg_left kl (Nat.cast_nonneg N)).trans time.le
    obtain ⟨z,bf,_,ze,_,_,init,diff,force,_,cl⟩ := solve n N _ u short (mul_pos hl.1 pk) (kl.trans kt) tl start
    have close := cl x ix N le_rfl ux sx
    have error := cubic _ _ x z hg (mul_pos hl.1 pk) (kl.trans ke) tl hr clear.le sx bf cap
      (fun i hi => EdgeRegular.weaken hh.le (by unfold M; linarith only [hP] : C ≤ M) (ze i hi))
      ux (fun i hi => ⟨diff i hi,force i hi⟩) close (by rw [ix]; exact seed_transfer shift init)
    refine ⟨fun i hi => edge_clearance clear.le (bf i hi) (close i hi),?_⟩
    intro i hi
    have better := improve ((error i hi.le).midpoint (error (i+1) hi)) (ze i hi)
    exact EdgeRegular.weaken hh.le (by linarith only [hP] : C+1 ≤ C+P+1) better
  obtain ⟨x,ini,ins,cap,run⟩ := regular_run U κ e μ (T/N) N u (by positivity : 0 < ρ/2)
    (by unfold M; linarith only : C+P+1 < M) initial ie gain
  have close := common x ini N le_rfl run ins
  have error := cubic _ _ x v hg pk ke time.le hr clear.le ins buf cap
    (fun i hi => EdgeRegular.weaken hh.le (by unfold M; linarith only [hP] : C ≤ M) (edge i hi))
    run (fun i hi => ⟨mix i hi,res i hi⟩) close (by rw [ini]; exact seed_transfer shift proj)
  have bd (i : ℕ) (hi : i < N) : StepBounds (moves n) (spacing n) κ B (T/N) (x i) (x (i+1)) :=
    step _ _ _ _ _ hh pk.le (ins i hi.le) (ins _ hi) (run i hi) (cap i hi)
  have det := uniq _ _ _ N x ((abs_of_pos hh).le.trans hx) hh.ne' pk.le kz (moves_commute n) ins run bd
  refine ⟨x,v,⟨ini,ins,bd,det,?_⟩,
    fun i hi => improve (error i hi) (ve i hi),
    fun i hi => sample_slope (slope_control (error i hi)) (sl i hi),
    close,error,fun i hi => slope_control (error i hi),
    fun i hi => slope_control ((error i hi.le).midpoint (error (i+1) hi))⟩
  intro i hi z
  have g := guard n pn N qn U _ _ _ _ (buf i hi.le) (inc i hi) (close i hi.le) (close _ hi)
  exact ⟨fun hz => det.unique i hi z (g.2 z hz.2) hz.1,
    fun hz => hz.symm ▸ (show Accept κ e μ T n N (x i) (x (i+1)) from ⟨run i hi,g.1⟩)⟩

theorem regular_path (hk : κ ≠ 0) (he : e ≠ 0) (ht : 0 < T) (hF : 0 ≤ F)
    (hp : ∀ Y ∈ U.chart, (Physical.q Y).PosDef) (hq : ∀ Y ∈ U.chart, Timelike Y)
    (E : RegRefRate U κ e μ T A f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ n₀ N₀ : ℕ, ∀ n ≥ n₀, ∀ N ≥ N₀, ∀ u : Phase (Grid n),
    (∀ i, observedRms (moves n) (spacing n) (translate (axis (n+1) i)
      (u - samplePhase f n 0) - (u - samplePhase f n 0)) ≤ F * spacing n ^ 3) →
    observedRms (moves n) (spacing n) (u - samplePhase f n 0) ≤ A*(spacing n)^2 →
    ∃ x, RegularRun U κ e μ T B n N u x := by
  obtain ⟨B,_,_,_,hB,_,_,_,r,s,solve⟩ := regular_path_full hk he ht hF hp hq E
  refine ⟨B,hB,r,s,?_⟩
  intro n hn N hN u inc start
  obtain ⟨x,_,result⟩ := solve n hn N hN u inc start
  exact ⟨x,result.1⟩

#print axioms regular_path_full
#print axioms regular_path
end EMKG.Full.Geometry.Charged.Jets.Cauchy
