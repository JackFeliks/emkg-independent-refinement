import ConstraintADM
import ConstraintConservation
import ConstraintTrace

/-! The two nonuniform charged developments on a common positive interval.
The canonical evolution, smooth uniqueness, Gauss law, integrated Hamiltonian
and projected limits are unconditional. Pointwise ADM propagation uses the
separate instantaneous bracket hypothesis on the same development. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Set Physical Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff Real
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

structure ChargedEndpoint (b f : Fields) (T : ℝ) : Prop where
  ht : 0 < T
  hf : RegularFields f
  hp : PeriodicFields f
  eq : SliceEq f b
  A : ∀ x ∈ cube, AnalyticAt ℝ (fieldValue f) (0,x)
  law : VariationalLaw 1 2 1 T f
  G : ∀ x, continuumGauss 2 f (0,x) = 0
  init : ∀ x, gravityZero 1 2 1 f (0,x) ∧ primaryZero f (0,x)
  charts : SliceCharts T f
  smaller : ∀ τ ∈ Ioc 0 T, ProjectedLimit 1 2 1 τ b f
  integrated : ∀ t ∈ Icc 0 T, continuumH 1 2 1 f t = 0 ∧
    ∀ n : ℕ, iteratedDeriv n (continuumH 1 2 1 f) t = 0 ∧
      spatialIntegral (D n (fun z => continuumDensity 1 2 1 (fieldJet f z))) t = 0
  nonuniform : 2 * charge (f.p (0,0)) (f.φ (0,0)) = -1 ∧
    2 * charge (f.p (0,fun _ => π)) (f.φ (0,fun _ => π)) = 1 ∧
    normalMatterEnergy 2 1 f (0,0) < normalMatterEnergy 2 1 f (0,fun _ => π/2)

namespace ChargedEndpoint
variable {b f : Fields} {T : ℝ} (h : ChargedEndpoint b f T)
include h

theorem grid : ProjectedLimit 1 2 1 T b f := h.smaller T ⟨h.ht,le_rfl⟩

theorem gauss (t : ℝ) (ht : t ∈ Icc 0 T) (x : Spatial) : continuumGauss 2 f (t,x) = 0 :=
  (ADM.instant_of_law (by norm_num) h.hf h.hp h.law h.G t ht x).2

theorem unique {g : Fields} {S : ℝ} (hg : RegularFields g) (pg : PeriodicFields g)
    (eg : SliceEq g b) (law : VariationalLaw 1 2 1 S g) :
    ∀ t ∈ Icc 0 (min T S), ∀ x : Spatial, fieldValue f (t,x) = fieldValue g (t,x) := by
  have C : SliceCharts (min S T) f := fun t ht =>
    h.charts t ⟨ht.1,ht.2.trans_le (min_le_right S T)⟩
  have U := smooth_slab_unique one_ne_zero (by norm_num) hg h.hf pg h.hp
    (fun x => (eg x).trans (h.eq x).symm) law h.law C
  rw [min_comm]
  exact fun t ht x => (U t ht x).symm

theorem restrict {τ : ℝ} (p : τ ∈ Ioc 0 T) : ChargedEndpoint b f τ :=
  ⟨p.1,h.hf,h.hp,h.eq,h.A,fun t ht => h.law t ⟨ht.1,ht.2.trans p.2⟩,h.G,h.init,
   fun t ht => h.charts t ⟨ht.1,ht.2.trans_le p.2⟩,
   fun t ht => h.smaller t ⟨ht.1,ht.2.trans p.2⟩,
   fun t ht => h.integrated t ⟨ht.1,ht.2.trans p.2⟩,h.nonuniform⟩

theorem conditional (Q : ADM.Brackets 1 2 1 f) :
    ∃ τ ∈ Ioc 0 T, ConstraintsOn 1 2 1 τ f :=
  ADM.propagate one_ne_zero (by norm_num) h.ht h.hf h.hp h.law h.G h.init h.A Q

theorem conditional_limit (Q : ADM.Brackets 1 2 1 f) :
    ∃ τ ∈ Ioc 0 T, ConstraintsOn 1 2 1 τ f ∧ ChargedEndpoint b f τ ∧
      ProjectedLimit 1 2 1 τ b f := by
  obtain ⟨τ,p,C⟩ := h.conditional Q
  exact ⟨τ,p,C,h.restrict p,h.smaller τ p⟩

end ChargedEndpoint

private theorem shrink_development {b f : Fields} {T τ : ℝ}
    (h : SliceDevelopment 1 2 1 T b f) (p : τ ≤ T) : SliceDevelopment 1 2 1 τ b f := by
  obtain ⟨e,l,⟨I,ho,hc,hi,r,s⟩,A,ao,ac,ad,x⟩ := h
  have incl : Icc 0 τ ⊆ Icc 0 T := Icc_subset_Icc le_rfl p
  exact ⟨e,fun t ht => l t (incl ht),⟨I,ho,hc,incl.trans hi,r,s⟩,
    A,ao,ac,ad,fun t ht => x t (incl ht)⟩

theorem charged_endpoints :
    ∀ b ∈ ({sineData.fields 1 2 1, magneticExample.fields 1 2 1} : Set Fields),
      ∃ (f : Fields) (T : ℝ), ChargedEndpoint b f T := by
  intro b hb
  obtain ⟨f,T,ht,hf,pf,eq,A,law,P,H⟩ := charged_H_examples b hb
  have reg : SlabRegular univ f :=
    ⟨fun _ _ => hf.X.contDiffAt,fun _ _ => hf.P.contDiffAt,fun i _ _ => (hf.A i).contDiffAt,
     fun _ _ => hf.φ.contDiffAt,fun i _ _ => (hf.E i).contDiffAt,fun _ _ => hf.p.contDiffAt,
     fun z _ => hf.det z,fun z _ => hf.lapse z⟩
  have per : SlabPeriodic univ f :=
    ⟨fun t _ => pf.X t,fun t _ => pf.P t,fun i t _ => pf.A i t,fun t _ => pf.φ t,
     fun i t _ => pf.E i t,fun t _ => pf.p t⟩
  have X (x : Spatial) : b.X (0,x) = Gowdy.config 1 1 := by
    rcases Set.mem_insert_iff.mp hb with (rfl | h)
    · rfl
    · rw [show b = magneticExample.fields 1 2 1 from h]
      rfl
  obtain ⟨τ,p,dev⟩ := local_chart_from_slice ht isOpen_univ convex_univ (subset_univ _)
    reg per law eq (fun x _ => by rw [X]; exact Gowdy.metric_positive 1 1 zero_lt_one zero_lt_one)
    (fun x _ => by rw [X]; exact Gowdy.shift_config 1 1)
  have G (x : Spatial) : continuumGauss 2 f (0,x) = 0 := by
    obtain ⟨y,hy,hxy⟩ := periodic_representative x
    rw [continuumGauss_periodic 2 hf pf 0 x y hxy]
    exact P.1 0 (left_mem_Icc.mpr ht.le) y hy
  refine ⟨f,τ,p.1,hf,pf,eq,A,dev.2.1,G,?_,?_,?_,fun t h => H t ⟨h.1,h.2.trans p.2⟩,?_⟩
  · rcases Set.mem_insert_iff.mp hb with (rfl | h)
    · exact spatial_gravity_initial sineData one_ne_zero (by norm_num) hf eq
    · rw [show b = magneticExample.fields 1 2 1 from h] at eq
      exact magnetic_gravity_initial magneticExample one_ne_zero (by norm_num) hf eq
  · obtain ⟨B,ho,hc,ad,cover⟩ := dev.2.2.2
    exact fun t h => ⟨B,ho,hc,fun _ hx => ad _ hx,cover t ⟨h.1,h.2.le⟩⟩
  · intro s hs
    have D := shrink_development dev hs.2
    rcases Set.mem_insert_iff.mp hb with (rfl | h)
    · exact sineData.continuation_limit one_ne_zero (by norm_num) hs.1.le D
    · rw [show b = magneticExample.fields 1 2 1 from h] at D ⊢
      exact magneticExample.continuation_limit one_ne_zero (by norm_num) hs.1.le D
  · rcases Set.mem_insert_iff.mp hb with (rfl | h)
    · have K := matter_trace 2 1 hf (sineData.regular 1 2 1) eq
      rw [(K _).1,(K _).1,(K _).2.1,(K _).2.1]
      exact sine_nonuniform 1 1
    · rw [show b = magneticExample.fields 1 2 1 from h] at eq
      have K := matter_trace 2 1 hf (magneticExample.regular 1 2 1) eq
      rw [(K _).1,(K _).1,(K _).2.1,(K _).2.1]
      refine ⟨magnetic_nonuniform.2.1,magnetic_nonuniform.2.2.1,?_⟩
      rw [initial_magnetic_energies.1,initial_magnetic_energies.2]
      norm_num

theorem charged_together :
    ∃ (f g : Fields) (T : ℝ), 0 < T ∧
      ChargedEndpoint (sineData.fields 1 2 1) f T ∧
      ChargedEndpoint (magneticExample.fields 1 2 1) g T ∧
      xyMagnetic f (0,0) = 0 ∧ xyMagnetic g (0,0) = 1 := by
  obtain ⟨f,S,F⟩ := charged_endpoints _ (Set.mem_insert _ _)
  obtain ⟨g,R,B⟩ := charged_endpoints (magneticExample.fields 1 2 1) (by simp)
  have p := lt_min F.ht B.ht
  refine ⟨f,g,min S R,p,F.restrict ⟨p,min_le_left _ _⟩,B.restrict ⟨p,min_le_right _ _⟩,?_,?_⟩
  · rw [(matter_trace 2 1 F.hf (sineData.regular 1 2 1) F.eq _).2.2.1]
    simp [xyMagnetic,SpatialData.fields,spatialD]
  · rw [(matter_trace 2 1 B.hf (magneticExample.regular 1 2 1) B.eq _).2.2.1]
    exact magnetic_nonuniform.2.2.2.1

#print axioms charged_endpoints
#print axioms charged_together
#print axioms ChargedEndpoint.unique
#print axioms ChargedEndpoint.conditional_limit
end EMKG.Full.Geometry.Charged.Jets
