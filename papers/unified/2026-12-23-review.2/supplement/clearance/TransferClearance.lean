import RegPath

/-! A same-region consequence of the public statements in RegPath and RegRefSpec.
The comparison exposed by ComparedRun need not be identified with the
one used here. No fixed choice of comparison over meshes is required. -/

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
open Repair.ProductWords (axis)
open Algebra

theorem regular_path_clearance {κ e μ T A F : ℝ} {f : Fields} {U : Region}
    (hk : κ ≠ 0) (he : e ≠ 0) (ht : 0 < T) (hF : 0 ≤ F)
    (hp : ∀ Y ∈ U.chart, (Physical.q Y).PosDef) (hq : ∀ Y ∈ U.chart, Timelike Y)
    (E : RegRefRate U κ e μ T A f) :
    ∃ B ρ : ℝ, 0 ≤ B ∧ 0 < ρ ∧ ∃ n₀ N₀ : ℕ, ∀ n ≥ n₀, ∀ N ≥ N₀, ∀ u : Phase (Grid n),
    (∀ i, observedRms (moves n) (spacing n) (translate (axis (n+1) i)
      (u - samplePhase f n 0) - (u - samplePhase f n 0)) ≤ F * spacing n ^ 3) →
    observedRms (moves n) (spacing n) (u - samplePhase f n 0) ≤ A*(spacing n)^2 →
    ∃ x, RegularRun U κ e μ T B n N u x ∧
      ∀ i ≤ N, BufferAt U (moves n) (spacing n) (x i) ρ := by
  obtain ⟨B,hB,r,s,path⟩ := regular_path hk he ht hF hp hq E
  obtain ⟨η,δ,D,ρ,L,C,P,hη,hδ,_,hr,_,_,_,solve⟩ := E
  obtain ⟨p,q,cut⟩ := grid_cutoffs ht hη hδ
  obtain ⟨m,ready⟩ := eventually_atTop.1
    ((pointDiameter_zero (D/2)).eventually_lt_const (show 0 < ρ/2 by positivity))
  refine ⟨B,ρ/2,hB,half_pos hr,max m (max r p),max s q,?_⟩
  intro n hn N hN u shift start
  obtain ⟨mn,rn,pn⟩ := (show m ≤ n ∧ r ≤ n ∧ p ≤ n by simpa only [max_le_iff] using hn)
  obtain ⟨sn,qn⟩ := max_le_iff.mp hN
  obtain ⟨x,run⟩ := path n rn N sn u shift start
  obtain ⟨sh,_,pk,sk,time⟩ := cut n pn N qn
  obtain ⟨v,buf,_,_,_,_,_,_,_,_,common⟩ := solve n N _ u sh pk sk time.le start
  have upd (i : ℕ) (hi : i < N) : Update (moves n) (spacing n) κ e μ (T/N) (x i) (x (i+1)) :=
    ((run.only i hi (x (i+1))).mpr rfl).1
  have close := common x run.start N le_rfl upd run.inside
  exact ⟨x,run,fun i hi => edge_clearance (ready n mn).le (buf i hi) (close i hi)⟩

#print axioms regular_path_clearance
end EMKG.Full.Geometry.Charged.Jets.Cauchy
