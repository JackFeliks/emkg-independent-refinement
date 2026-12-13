import ConstraintPrimary
import IsoDifferential
import HomogeneousLaw

/-! The electric and magnetic initial slice. All matter variables and both
ordered curl entries are varied independently in the full Hamiltonian. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical ScalarVariation Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

namespace MagneticFlux

def curl (D : ℝ) (i j : Axis) :=
  (if j=1 ∧ i=0 then D else 0) - (if i=1 ∧ j=0 then D else 0)

def coefficients (B L D : ℝ) (p : Plane) : OJet :=
  (0,((4*L^2+1,0),p),
    ((fun i => if i=1 then 4*L else 0),(fun i => if i=0 then B else 0)),
    (0,fun i => (0,if i=1 then 2*L else 0)),fun i j => curl D i j / 2)

private def energyVar (C B L D : ℝ) (p : Plane) (U : OJet) :=
  let φ₁ := affine 1 U.2.1.1.1
  let φ₂ := affine 0 U.2.1.1.2
  let π₁ := affine p.1 U.2.1.2.1
  let π₂ := affine p.2 U.2.1.2.2
  let eA := fun i => const 2 * affine (if i=1 then L else 0) (U.2.2.1.1 i)
  let w₁ := fun i => affine 0 (U.2.2.2.1.2 i).1 - eA i * φ₂
  let w₂ := fun i => affine 0 (U.2.2.2.1.2 i).2 + eA i * φ₁
  let F := fun i j => affine (curl D i j) (U.2.2.2.2 i j)
  let E := fun i => affine (if i=0 then B else 0) (U.2.2.1.2 i)
  const C + (((sum fun i => E i * E i) + (π₁*π₁+π₂*π₂)) * const (2:ℝ)⁻¹ +
     const (1/4) * (sum fun i => sum fun j => F i j * F i j) +
     const (1/2) * ((sum fun i => w₁ i * w₁ i + w₂ i * w₂ i) + (φ₁*φ₁+φ₂*φ₂)))

private theorem slope (C B L D : ℝ) (p : Plane) (U : OJet) :
    (energyVar C B L D p U).slope = odot (coefficients B L D p) U := by
  simp (config := {decide := true}) [energyVar,Fin.sum_univ_three,curl,odot,coefficients,dot]
  ring

private def gravityTerm (g : GJet) := kinetic 1 g.1 g.2.1 + curvature 1 g.1 g.2.2.1 +
  transport g.1 g.2.1 g.2.2.1 + driver 1 g.1 g.2.1 g.2.2.1

variable (d : MagneticData) (z : SpaceTime)

private theorem curve (U : OJet) :
    let f := d.fields 1 2 1
    let x := z.2 0
    (fun r : ℝ => continuumDensity 1 2 1 (fieldJet f z + r • ((0,U.2) : OJet))) =
      (energyVar (gravityTerm (fieldJet f z).1) (d.B x) (d.L x) (deriv d.L x) (f.p z) U).curve := by
  have I (i j : Axis) : inv ((d.fields 1 2 1).X z) i j = (1:Mat) i j := by
    simp [inv,d.metric_value]
  have F (i : Axis) : spatialD (d.fields 1 2 1).φ z i = 0 := by
    simp [MagneticData.fields,SpatialData.fields,spatialD]
  have H := magnetic_slice_flat d 1 2 1
  dsimp only
  funext r
  simp only [continuumDensity,gravityTerm,fieldJet,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
    Prod.smul_snd,smul_zero,add_zero,zero_add,Pi.add_apply,Pi.smul_apply,Pi.zero_apply,
    smul_eq_mul,H.lapse,H.shiftX,d.metric_value,d.volume_value,I,d.vector_deriv,F,chargedD,dot,
    energyVar,curve_sum,curve_add,curve_sub,curve_mul,curve_const,curve_affine,curl]
  simp [MagneticData.fields,SpatialData.fields,Matrix.one_apply,div_eq_mul_inv]

theorem work (U : OJet) :
    let f := d.fields 1 2 1
    let x := z.2 0
    odot (continuumFlux 1 2 1 f z) (0,U.2) =
      odot (coefficients (d.B x) (d.L x) (deriv d.L x) (f.p z)) U := by
  have H := homogeneous_line_change _ _ ((0,U.2) : OJet)
    ((continuumDensity_smooth 1 2 1 _ (d.regular 1 2 1) z).differentiableAt (by simp))
  rw [curve d z U] at H
  dsimp only
  rw [continuumFlux,represent_pair]
  exact (H.unique (ScalarVariation.tangent _)).trans (slope _ _ _ _ _ U)

theorem flux :
    let f := d.fields 1 2 1
    let x := z.2 0
    (continuumFlux 1 2 1 f z).2 =
      (coefficients (d.B x) (d.L x) (deriv d.L x) (f.p z)).2 := by
  let f := d.fields 1 2 1
  let x := z.2 0
  suffices ((0,(continuumFlux 1 2 1 f z).2) : OJet) =
      coefficients (d.B x) (d.L x) (deriv d.L x) (f.p z) by
    have H := congrArg Prod.snd this
    exact H
  apply odot_ext
  intro U
  dsimp only [f,x]
  rw [← work d z U]
  simp [odot]

#print axioms flux
end MagneticFlux
end EMKG.Full.Geometry.Charged.Jets.ADM
