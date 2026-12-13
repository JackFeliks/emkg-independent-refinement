import ChargedSpatialData
import IsoDifferential
import HomogeneousLaw

/-! Initial matter derivative in all independent jet directions. The spatial
charge profile need not be constant. Gravity is held fixed in this partial
variation, with no restriction on the gravitational momentum. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.SpatialData
open Physical ScalarVariation Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000

private def slice (X W : V) (E : Spatial) (p : Plane) : OJet :=
  ((X,W,0,0),((1,0),p),(0,E),(0,0),0)

private def energyVar (G e μ : ℝ) (E : Spatial) (p : Plane) (U : OJet) :=
  let φ₁ := affine 1 U.2.1.1.1
  let φ₂ := affine 0 U.2.1.1.2
  let π₁ := affine p.1 U.2.1.2.1
  let π₂ := affine p.2 U.2.1.2.2
  let eA := fun i => const e * affine 0 (U.2.2.1.1 i)
  let v₁ := fun i => affine 0 (U.2.2.2.1.2 i).1 - eA i * φ₂
  let v₂ := fun i => affine 0 (U.2.2.2.1.2 i).2 + eA i * φ₁
  let D := fun i => affine (E i) (U.2.2.1.2 i)
  let B := fun i j => affine 0 (U.2.2.2.2 i j)
  const G + (const (1/2) * ((sum fun i => D i * D i) + (π₁*π₁ + π₂*π₂)) +
    const (1/4) * (sum fun i => sum fun j => B i j * B i j) +
    const (1/2) * ((sum fun i => v₁ i * v₁ i + v₂ i * v₂ i) +
      const (μ^2) * (φ₁*φ₁ + φ₂*φ₂)))

private theorem slope_energyVar (G e μ : ℝ) (E : Spatial) (p : Plane) (U : OJet) :
    (energyVar G e μ E p U).slope =
    μ^2*U.2.1.1.1 + dot p U.2.1.2 + ∑ i, E i * U.2.2.1.2 i := by
  simp [energyVar,dot,Fin.sum_univ_three]
  ring

private theorem curve_energyVar (κ e μ : ℝ) (X W : V) (E : Spatial) (p : Plane) (U : OJet)
    (hx : q X = 1) (hn : N X = 1) (hs : shift X = 0) :
    (fun r : ℝ => continuumDensity κ e μ (slice X W E p + r • ((0,U.2) : OJet))) =
      (energyVar (kinetic κ X W + curvature κ X 0 + transport X W 0 + driver κ X W 0)
        e μ E p U).curve := by
  funext r
  simp only [continuumDensity,slice,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_zero,add_zero,zero_add,Pi.add_apply,Pi.smul_apply,
    Pi.zero_apply,smul_eq_mul,hn,hs,Physical.vol,Physical.inv,hx,chargedD,dot,
    energyVar,curve_sum,curve_add,curve_sub,curve_mul,curve_const,curve_affine]
  simp [Matrix.one_apply,ite_mul,mul_ite]
  ring

variable (d : SpatialData) (κ e μ : ℝ)

private theorem jet_slice (z : SpaceTime) :
    let b := d.fields κ e μ
    fieldJet b z = slice (b.X z) (b.P z) (fun i => b.E i z) (b.p z) := by
  simp [fieldJet,fields,slice,spatialD]
  refine ⟨?_,rfl,?_,rfl⟩ <;> funext i <;> simp [spatialD]

theorem matter_work (z : SpaceTime) (U : OJet) :
    let b := d.fields κ e μ
    odot (continuumFlux κ e μ b z) (0,U.2) =
      μ^2*U.2.1.1.1 + dot (b.p z) U.2.1.2 + ∑ i, b.E i z * U.2.2.1.2 i := by
  let b := d.fields κ e μ
  have H := homogeneous_line_change _ _ ((0,U.2) : OJet)
    ((continuumDensity_smooth κ e μ b (d.regular κ e μ) z).differentiableAt (by simp))
  have hn : N (b.X z) = 1 := by simp [b,fields]
  have hs : shift (b.X z) = 0 := by ext i; simp [b,fields]
  have h := curve_energyVar κ e μ (b.X z) (b.P z) (fun i => b.E i z) (b.p z) U
    (d.metric_value κ e μ z) hn hs
  have H' : (fun r : ℝ => continuumDensity κ e μ (fieldJet b z + r • ((0,U.2) : OJet))) =
      (energyVar (kinetic κ (b.X z) (b.P z) + curvature κ (b.X z) 0 +
        transport (b.X z) (b.P z) 0 + driver κ (b.X z) (b.P z) 0) e μ (fun i => b.E i z)
          (b.p z) U).curve := by rw [show fieldJet b z = _ from d.jet_slice κ e μ z]; exact h
  rw [H'] at H
  dsimp only [continuumFlux]
  rw [represent_pair]
  exact (H.unique (ScalarVariation.tangent _)).trans (slope_energyVar _ _ _ _ _ _)

end EMKG.Full.Geometry.Charged.SpatialData
