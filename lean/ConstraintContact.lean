import ConstraintContactAlgebra

/-! The ADM constraints preserve every finite order of temporal contact.
The same calculations track periodicity through the spatial derivatives. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Physical Repair.Midpoint Repair.Midpoint.Gauge
open scoped ContDiff Matrix
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

namespace ConstraintContact

structure Data (n : ℕ) (f g : Fields) : Prop where
  hf : RegularFields f
  hg : RegularFields g
  contact : Contact n (fieldValue f) (fieldValue g)

namespace Data
variable {n : ℕ} {f g : Fields} (h : Data n f g)
include h

theorem fields :
    Linked n (PeriodicFields f) (fieldValue f) (fieldValue g) :=
  ⟨field_smooth h.hf,field_smooth h.hg,h.contact,field_periodic⟩

theorem config : Linked n (PeriodicFields f) f.X g.X :=
  h.fields.map (fun x => x.1.1) (by fun_prop)

theorem volume :
    Linked n (PeriodicFields f) (fun z => vol (f.X z)) (fun z => vol (g.X z)) :=
  h.config.mapAt vol (fun z => cd_vol contDiffAt_id (h.hf.det z))
    (fun z => cd_vol contDiffAt_id (h.hg.det z))

theorem invMetric (i j : Axis) :
    Linked n (PeriodicFields f) (fun z => (q (f.X z))⁻¹ i j) (fun z => (q (g.X z))⁻¹ i j) :=
  h.config.mapAt (fun x => inv x i j) (fun z => cd_inv contDiffAt_id (h.hf.det z) i j)
    (fun z => cd_inv contDiffAt_id (h.hg.det z) i j)

theorem potential (i : Axis) : Linked n (PeriodicFields f) (f.A i) (g.A i) :=
  h.fields.map (fun x => x.2.1.1 i) (by fun_prop)

theorem electric (i : Axis) : Linked n (PeriodicFields f) (f.E i) (g.E i) :=
  h.fields.map (fun x => x.2.2.1 i) (by fun_prop)

theorem scalar : Linked n (PeriodicFields f) f.φ g.φ :=
  h.fields.map (fun x => x.2.1.2) (by fun_prop)

theorem momentum : Linked n (PeriodicFields f) f.p g.p :=
  h.fields.map (fun x => x.2.2.2) (by fun_prop)

theorem covariant (e : ℝ) (i : Axis) :
    Linked n (PeriodicFields f) (fun z => chargedD e (f.A i z) (f.φ z) (spatialD f.φ z i))
      (fun z => chargedD e (g.A i z) (g.φ z) (spatialD g.φ z i)) :=
  ((h.potential i).pair (h.scalar.pair (h.scalar.spatial i))).map
    (fun x => chargedD e x.1 x.2.1 x.2.2) (by unfold chargedD; fun_prop)

theorem normalEnergy (e μ : ℝ) :
    Linked n (PeriodicFields f) (normalMatterEnergy e μ f) (normalMatterEnergy e μ g) := by
  have B (i j : Axis) := ((h.potential j).spatial i).sub ((h.potential i).spatial j)
  have W := h.covariant e
  have nz {b : Fields} (hb : RegularFields b) (z : SpaceTime) : 2 * vol (b.X z)^2 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero _ (Real.sqrt_pos.mpr (hb.det z)).ne')
  have E := h.electric
  have I := h.invMetric
  have e1 := Linked.sum fun i => Linked.sum fun j =>
    (((h.config.metric i j).mul (E i)).mul (E j))
  have e2 := Linked.sum fun i => Linked.sum fun j => Linked.sum fun k => Linked.sum fun l =>
    (((I i k).mul (I j l)).mul (B i j)).mul (B k l)
  have e3 := Linked.sum fun i => Linked.sum fun j => (I i j).mul ((W i).planeDot (W j))
  exact ((((e1.add (h.momentum.planeDot h.momentum)).div
    ((Linked.const 2).mul h.volume.sq) (nz h.hf) (nz h.hg)).add (e2.div_const 4))).add
      ((e3.add ((Linked.const (μ^2)).mul (h.scalar.planeDot h.scalar))).div_const 2)

theorem flux (e : ℝ) (j : Axis) :
    Linked n (PeriodicFields f) (matterMomentum e f j) (matterMomentum e g j) := by
  have M := Linked.sum fun i =>
    (h.electric i).mul (((h.potential i).spatial j).sub ((h.potential j).spatial i))
  exact (M.add (h.momentum.planeDot (h.covariant e j))).div h.volume
    (fun z => (Real.sqrt_pos.mpr (h.hf.det z)).ne')
    (fun z => (Real.sqrt_pos.mpr (h.hg.det z)).ne')

theorem connection (k i j : Axis) :
    Linked n (PeriodicFields f) (spatialLeviCivita f.X k i j) (spatialLeviCivita g.X k i j) := by
  have D (a b c : Axis) := (h.config.metric a b).spatial c
  exact (Linked.sum fun a => (h.invMetric k a).mul
    (((D j a i).add (D i a j)).sub (D i j a))).div_const 2

theorem ricci (i j : Axis) :
    Linked n (PeriodicFields f) (spatialRicci (spatialLeviCivita f.X) i j)
      (spatialRicci (spatialLeviCivita g.X) i j) := by
  have G := h.connection
  exact Linked.sum fun k =>
    (((G k i j).spatial k).sub ((G k i k).spatial j)).add
      (Linked.sum fun l => ((G k k l).mul (G l i j)).sub ((G k j l).mul (G l i k)))

theorem curvature :
    Linked n (PeriodicFields f) (spatialScalar f.X) (spatialScalar g.X) :=
  Linked.sum fun i => Linked.sum fun j => (h.invMetric i j).mul (h.ricci i j)

theorem second (κ : ℝ) (i j : Axis) :
    Linked n (PeriodicFields f) (fun z => admK κ f z i j) (fun z => admK κ g z i j) := by
  have X := h.config.metric
  have P : Linked n (PeriodicFields f) f.P g.P :=
    h.fields.map (fun x => x.1.2) (by fun_prop)
  have B := Linked.product X P.metric
  have C := Linked.product B X
  have V := (Linked.const κ).div h.volume (fun z => (Real.sqrt_pos.mpr (h.hf.det z)).ne')
    (fun z => (Real.sqrt_pos.mpr (h.hg.det z)).ne')
  exact V.mul ((C i j).sub (((Linked.trace B).div_const 2).mul (X i j)))

theorem ham (κ e μ : ℝ) :
    Linked n (PeriodicFields f) (hamC κ e μ f) (hamC κ e μ g) := by
  have B := Linked.product (h.second κ) h.invMetric
  exact ((h.curvature.add (Linked.trace B).sq).sub
    (Linked.trace (Linked.product B B))).sub ((Linked.const κ).mul (h.normalEnergy e μ))

theorem vacuum (κ : ℝ) (j : Axis) :
    Linked n (PeriodicFields f) (GaugeExample.vacuumMomentum f.X (admK κ f) j)
      (GaugeExample.vacuumMomentum g.X (admK κ g) j) := by
  have B := Linked.product h.invMetric (h.second κ)
  have L (i j : Axis) := (B i j).sub ((Linked.trace B).mul (Linked.const ((1:Mat) i j)))
  have G := h.connection
  exact Linked.sum fun a => ((L a j).spatial a).add
    (Linked.sum fun b => ((G a a b).mul (L b j)).sub ((G b a j).mul (L a b)))

theorem mom (κ e : ℝ) (j : Axis) :
    Linked n (PeriodicFields f) (momC κ e f j) (momC κ e g j) :=
  (h.vacuum κ j).sub ((Linked.const (κ/2)).mul (h.flux e j))

end Data
end ConstraintContact

theorem gravity_contact (κ e μ : ℝ) {f g : Fields} {n : ℕ}
    (hf : RegularFields f) (hg : RegularFields g)
    (h : Contact n (fieldValue f) (fieldValue g)) :
    Contact n (hamC κ e μ f) (hamC κ e μ g) ∧
    ∀ j, Contact n (momC κ e f j) (momC κ e g j) := by
  have d : ConstraintContact.Data n f g := ⟨hf,hg,h⟩
  exact ⟨(d.ham κ e μ).agrees,fun j => (d.mom κ e j).agrees⟩

theorem gravity_periodic (κ e μ : ℝ) {f : Fields} (hf : RegularFields f) (hp : PeriodicFields f) :
    FieldPeriodic (hamC κ e μ f) ∧ ∀ j, FieldPeriodic (momC κ e f j) := by
  have d : ConstraintContact.Data 0 f f := ⟨hf,hf,fun _ _ _ => rfl⟩
  exact ⟨(d.ham κ e μ).periodic hp,fun j => (d.mom κ e j).periodic hp⟩

theorem gravity_smooth (κ e μ : ℝ) {f : Fields} (hf : RegularFields f) :
    ContDiff ℝ ∞ (hamC κ e μ f) ∧ ∀ j, ContDiff ℝ ∞ (momC κ e f j) := by
  have d : ConstraintContact.Data 0 f f := ⟨hf,hf,fun _ _ _ => rfl⟩
  exact ⟨(d.ham κ e μ).left,fun j => (d.mom κ e j).left⟩

#print axioms gravity_contact
#print axioms gravity_periodic
#print axioms gravity_smooth
end EMKG.Full.Geometry.Charged.Jets
