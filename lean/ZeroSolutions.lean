import ZeroHamiltonian

/-! The concrete electric and magnetic evolutions now follow directly
from the trace estimate. Both conclusions concern the same canonical
fields as the corresponding lattice limit. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Set Filter Physical
open scoped ContDiff Topology
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 8192

open Repair.Midpoint Real
open scoped Real

theorem initial_magnetic_energies :
    let b := magneticExample.fields 1 2 1
    normalMatterEnergy 2 1 b (0,0) = 33/8 ∧
    normalMatterEnergy 2 1 b (0,fun _ => π/2) = 11 := by
  dsimp only
  rw [magneticExample.matter_energy,magneticExample.matter_energy]
  simp only [MagneticData.energy,SpatialData.energy,magneticExample,raisedSine_deriv]
  norm_num [raisedSine]

theorem magnetic_solution :
    let b := magneticExample.fields 1 2 1
    let x : SpaceTime := (0,0)
    let y : SpaceTime := (0,fun _ => π)
    MagneticSlice magneticExample 1 2 1 ∧
    ∃ (f : Fields) (T : ℝ), 0 < T ∧ RegularFields f ∧ PeriodicFields f ∧
      SliceEq f b ∧ (∀ a ∈ cube, AnalyticAt ℝ (fieldValue f) (0,a)) ∧
      VariationalLaw 1 2 1 T f ∧ ProjectedLimit 1 2 1 T b f ∧
      (∀ t ∈ Icc 0 T, ∀ a : Spatial, dt (prolong f) (t,a) =
        prolongRHS 1 2 1 (prolong f (t,a),spatialD (prolong f) (t,a))) ∧
      2 * charge (f.p x) (f.φ x) = -1 ∧ 2 * charge (f.p y) (f.φ y) = 1 ∧
      xyMagnetic f x = 1 ∧ xyMagnetic f y = -1 ∧
      matterMomentum 2 f 1 x = -2 ∧ matterMomentum 2 f 1 y = 2 ∧
      normalMatterEnergy 2 1 f x = 33/8 ∧ normalMatterEnergy 2 1 f (0,fun _ => π/2) = 11 ∧
      ∃ τ ∈ Ioc 0 T, ∀ t ∈ Icc 0 τ,
        2 * charge (f.p (t,0)) (f.φ (t,0)) < 0 ∧
        0 < 2 * charge (f.p (t,fun _ => π)) (f.φ (t,fun _ => π)) := by
  dsimp only
  obtain ⟨H,D⟩ := two_solutions.2
  obtain ⟨f,T,t,hf,p,eq,a,L,P,_⟩ := D.exists_solution
  refine ⟨H,f,T,t,hf,p,eq,a,L,P,(prolong_exact 1 2 1 T hf p).mp L,?_⟩
  have K := matter_trace 2 1 hf H.regular eq
  have A : 2 * charge (f.p (0,0)) (f.φ (0,0)) = -1 := by
    rw [(K _).1]
    exact magnetic_nonuniform.2.1
  have B : 2 * charge (f.p (0,fun _ => π)) (f.φ (0,fun _ => π)) = 1 := by
    rw [(K _).1]
    exact magnetic_nonuniform.2.2.1
  obtain ⟨_,_,_,r,s,i,j,_⟩ := magnetic_nonuniform
  refine ⟨A,B,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (K _).2.2.1.trans r
  · exact (K _).2.2.1.trans s
  · exact ((K _).2.2.2 _).trans i
  · exact ((K _).2.2.2 _).trans j
  · exact (K _).2.1.trans initial_magnetic_energies.1
  · exact (K _).2.1.trans initial_magnetic_energies.2
  let c (y : Spatial) (u : ℝ) := 2 * charge (f.p (u,y)) (f.φ (u,y))
  have C (y : Spatial) : Continuous (c y) := by
    have e : Continuous (fun u : ℝ => (u,y)) := continuous_id.prodMk continuous_const
    have X := hf.p.continuous.comp e
    have Y := hf.φ.continuous.comp e
    exact continuous_const.mul ((X.snd.mul Y.fst).sub (X.fst.mul Y.snd))
  have E : ∀ᶠ u in 𝓝 (0:ℝ), c 0 u < 0 ∧ 0 < c (fun _ => π) u :=
    ((C _).continuousAt.eventually (gt_mem_nhds (A.trans_lt (by norm_num)))).and
      ((C _).continuousAt.eventually (lt_mem_nhds (lt_of_lt_of_eq zero_lt_one B.symm)))
  obtain ⟨ε,d,I⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp (mem_nhdsWithin_of_mem_nhds E)
  exact ⟨min T ε,⟨lt_min t d,min_le_left _ _⟩,fun _ h => I ⟨h.1,h.2.trans (min_le_right _ _)⟩⟩


theorem electric_solution :
    let b := sineData.fields 1 2 1
    ChargedSlice 1 2 1 sineData ∧
    ∃ (f : Fields) (T : ℝ), 0 < T ∧ RegularFields f ∧ PeriodicFields f ∧
      SliceEq f b ∧ (∀ a ∈ cube, AnalyticAt ℝ (fieldValue f) (0,a)) ∧
      VariationalLaw 1 2 1 T f ∧ ProjectedLimit 1 2 1 T b f ∧
      2 * charge (f.p (0,0)) (f.φ (0,0)) = -1 ∧
      2 * charge (f.p (0,fun _ => π)) (f.φ (0,fun _ => π)) = 1 ∧
      normalMatterEnergy 2 1 f (0,0) < normalMatterEnergy 2 1 f (0,fun _ => π/2) ∧
      ∀ x : Spatial, longitudinalCurrent 2 f (0,x) = 0 ∧
        HasDerivAt (fun t => longitudinalCurrent 2 f (t,x)) (5*sin (x 0)) 0 := by
  dsimp only
  obtain ⟨H,D⟩ := two_solutions.1
  obtain ⟨f,T,t,hf,p,eq,a,L,P,_⟩ := D.exists_solution
  refine ⟨H,f,T,t,hf,p,eq,a,L,P,?_⟩
  have K := matter_trace 2 1 hf (sineData.regular 1 2 1) eq
  rw [(K _).1,(K _).1,(K _).2.1,(K _).2.1]
  obtain ⟨u,v,w⟩ := sine_nonuniform 1 1
  refine ⟨u,v,w,?_⟩
  have rate := (H.conditional t hf p L eq).2.1
  intro x
  obtain ⟨Z,J⟩ := rate x
  refine ⟨Z,?_⟩
  have F : -deriv (deriv sineData.B) (x 0)+(2:ℝ)^2*sineData.B (x 0) = 5*sin (x 0) := by
    simp only [sineData,Real.deriv_sin,Real.deriv_cos]
    ring
  rw [← F]
  exact J

#print axioms magnetic_solution
#print axioms electric_solution
end EMKG.Full.Geometry.Charged.Jets
