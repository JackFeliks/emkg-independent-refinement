import ContinuumDensity

/-! Continuum Euler operator for the independent local variables
(X,P,∂X,φ,p,A,E,∂φ,curl A). The sum runs over the ordered curl indices.
Both canonical momenta carry the negative variational derivative. -/
noncomputable section
namespace EMKG.Full
open Physical Repair.Midpoint Repair.Midpoint.Gauge
open scoped RealInnerProductSpace ContDiff
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 160000

def euler (g : SpaceTime → OJet) (z : SpaceTime) : CanonicalPoint :=
  (((g z).1.2.1, -((g z).1.1 - ∑ i, (spatialD g z i).1.2.2.1 i)),
   ((g z).2.2.1.2, (g z).2.1.2),
   (fun j => -((g z).2.2.1.1 j - ∑ i,
     ((spatialD g z i).2.2.2.2 i j - (spatialD g z i).2.2.2.2 j i)),
    -((g z).2.1.1 - ∑ i, (spatialD g z i).2.2.2.1.2 i)))

def timeField (f : Fields) (z : SpaceTime) : CanonicalPoint :=
  ((fderiv ℝ f.X z timeAxis, fderiv ℝ f.P z timeAxis),
   (fun i => fderiv ℝ (f.A i) z timeAxis, fderiv ℝ f.φ z timeAxis),
   (fun i => fderiv ℝ (f.E i) z timeAxis, fderiv ℝ f.p z timeAxis))

def stagger (v : SpaceTime → CanonicalPoint) (h : ℝ) (z : SpaceTime) : CanonicalPoint :=
  ((v z).1,
   (fun i => (v (z + (h/2) • direction i)).2.1.1 i, (v z).2.1.2),
   (fun i => (v (z + (h/2) • direction i)).2.2.1 i, (v z).2.2.2))

theorem stagger_zero (v : SpaceTime → CanonicalPoint) (z : SpaceTime) :
    stagger v 0 z = v z := by simp [stagger]

theorem signedTime_zero (f : Fields) (t h : ℝ) (x : Spatial) :
    signedTime f (0,t,h,x) = stagger (timeField f) h (t,x) := by
  simp only [signedTime, centeredAverage_zero, stagger, timeField]

/-- Pull a local covector back through the map setting the complementary
jet to zero and sharing the translated scalar at coincident sites. -/
def identifyT : OJet →L[ℝ] OJet := bounded {
  toFun := fun g => ((g.1.1,g.1.2.1,g.1.2.2.1,0),
    (g.2.1.1 + ∑ i, g.2.2.2.1.1 i,g.2.1.2),g.2.2.1,(0,g.2.2.2.1.2),g.2.2.2.2)
  map_add' := by
    intro x y
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Finset.sum_add_distrib,
      Prod.mk_add_mk, add_zero, add_add_add_comm x.2.1.1 y.2.1.1]
  map_smul' := by
    intro r x
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Prod.smul_mk,
      RingHom.id_apply, smul_zero, smul_add, Finset.smul_sum] }

theorem identifyT_apply (g : OJet) :
    identifyT g = ((g.1.1,g.1.2.1,g.1.2.2.1,0),
      (g.2.1.1 + ∑ i, g.2.2.2.1.1 i,g.2.1.2),g.2.2.1,(0,g.2.2.2.1.2),g.2.2.2.2) := rfl

theorem identify_adjoint (g u : OJet) : odot (identifyT g) u = odot g (identify u) := by
  rw [identifyT_apply]
  have hu : identify u = ((u.1.1,u.1.2.1,u.1.2.2.1,0),u.2.1,u.2.2.1,
      (fun _ => u.2.1.1,u.2.2.2.1.2),u.2.2.2.2) := rfl
  rw [hu]
  simp only [odot, Pi.zero_apply, inner_zero_right, inner_zero_left, dot, Prod.fst_add,
    Prod.snd_add, Fin.sum_univ_three, Prod.fst_zero, Prod.snd_zero,zero_mul]
  ring

#print axioms identify_adjoint
#print axioms signedTime_zero
end EMKG.Full
