import ChargedSpatialConstraints
import ChargedInitSpatial

/-! Free periodic longitudinal electric field, transverse vector potential,
and real scalar momentum. The scalar field has unit modulus. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged
open Physical Gowdy Repair.Midpoint Repair.Midpoint.Gauge Real
open scoped Matrix ContDiff Real
set_option maxHeartbeats 1700000

structure MagneticData extends SpatialData where
  L : ℝ → ℝ
  smoothL : ContDiff ℝ ∞ L
  periodicL : Function.Periodic L (2*π)

namespace MagneticData
variable (d : MagneticData) (κ e μ : ℝ)

def energy (e μ x : ℝ) :=
  d.toSpatialData.energy e μ x + ((deriv d.L x)^2 + (e*d.L x)^2)/2

def offDiag (κ x : ℝ) := -(κ/2)*(d.B x*d.L x)
def longitudinal (κ e μ x : ℝ) := 1/4 - κ/2*d.energy e μ x - (d.offDiag κ x)^2
def shapeMatrix (v j : ℝ) : Mat :=
  !![v,j,0; j,-1/2,0; 0,0,-1/2]
def secondForm (κ e μ : ℝ) (z : SpaceTime) :=
  shapeMatrix (d.longitudinal κ e μ (z.2 0)) (d.offDiag κ (z.2 0))
def fields (κ e μ : ℝ) : Fields :=
  {d.toSpatialData.fields κ e μ with
    P := fun z => initialMomentum κ (Gowdy.config 1 1) (d.secondForm κ e μ z)
    A := fun i z => if i=1 then d.L (z.2 0) else 0}

theorem symmetric (z : SpaceTime) : (d.secondForm κ e μ z).transpose = d.secondForm κ e μ z := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem smooth_offDiag : ContDiff ℝ ∞ (d.offDiag κ) :=
  contDiff_const.mul (d.smoothB.mul d.smoothL)

theorem smooth_longitudinal : ContDiff ℝ ∞ (d.longitudinal κ e μ) := by
  have B := d.smoothB
  have P := d.smoothP
  have L := d.smoothL
  have D := (contDiff_infty_iff_deriv.mp B).2
  have W := (contDiff_infty_iff_deriv.mp L).2
  have J := d.smooth_offDiag κ
  have T : ContDiff ℝ ∞ (d.toSpatialData.energy e μ) :=
    (((((B.pow 2).add (P.pow 2)).add ((D.neg.div_const e).pow 2)).add contDiff_const).div_const 2)
  have S : ContDiff ℝ ∞ (d.energy e μ) :=
    T.add (((W.pow 2).add (((contDiff_const (c := e)).mul L).pow 2)).div_const 2)
  exact (contDiff_const.sub (contDiff_const.mul S)).sub (J.pow 2)

theorem regular : RegularFields (d.fields κ e μ) := by
  have r := d.toSpatialData.regular κ e μ
  have x : ContDiff ℝ ∞ (fun z : SpaceTime => z.2 0) := by fun_prop
  have K (i j : Axis) : ContDiff ℝ ∞ (fun z => d.secondForm κ e μ z i j) := by
    fin_cases i <;> fin_cases j
    · exact (d.smooth_longitudinal κ e μ).comp x
    · exact (d.smooth_offDiag κ).comp x
    · exact contDiff_const
    · exact (d.smooth_offDiag κ).comp x
    all_goals exact contDiff_const
  refine ⟨r.X,initialMomentum_smooth κ r.X K r.det,?_,r.φ,r.E,r.p,r.det,r.lapse⟩
  intro i
  simp only [fields]
  split_ifs
  · exact d.smoothL.comp x
  · exact contDiff_const

theorem periodic : PeriodicFields (d.fields κ e μ) := by
  have r := d.toSpatialData.periodic κ e μ
  have D {g : ℝ → ℝ} (p : Function.Periodic g (2*π)) : Function.Periodic (deriv g) (2*π) := by
    have H : (fun x => g (x+2*π)) = g := funext p
    intro x
    rw [← deriv_comp_add_const,H]
  have C {F : ℝ → ℝ} (hp : Function.Periodic F (2*π)) {x y : Spatial}
      (h : ∀ j, ∃ k : ℤ, x j=y j+(k:ℝ)*(2*π)) : F (x 0)=F (y 0) := by
    obtain ⟨k,hk⟩ := h 0
    rw [hk,← zsmul_eq_mul,hp.zsmul k (y 0)]
  refine ⟨r.X,?_,?_,r.φ,r.E,r.p⟩
  · intro t x y h
    simp only [fields,secondForm,longitudinal,energy,offDiag,SpatialData.energy,
      C d.periodicB h,C d.periodicP h,C d.periodicL h,C (D d.periodicB) h,C (D d.periodicL) h]
  · intro i t x y h
    simp only [fields,C d.periodicL h]

theorem gauss (he : e≠0) (z : SpaceTime) : continuumGauss e (d.fields κ e μ) z = 0 :=
  by
    have D := SpatialData.axis_deriv d.smoothB z 0
    have Z (i : Axis) : spatialD (fun _ : SpaceTime => (0:ℝ)) z i=0 := by simp [spatialD]
    simp (config := {decide := true}) [continuumGauss,Fin.sum_univ_three,fields,
      SpatialData.fields,D,Z,charge]
    field_simp
    ring

theorem initialized (he : e≠0) : UnitInitialization e (d.fields κ e μ) := by
  apply unit_initialization he _ (d.regular κ e μ) (d.periodic κ e μ)
    (fun x _ => d.gauss κ e μ he (0,x))
  intro x _
  simp [fields,SpatialData.fields,dot]

end MagneticData
end EMKG.Full.Geometry.Charged
