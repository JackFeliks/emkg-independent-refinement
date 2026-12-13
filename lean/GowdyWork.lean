import GowdyFieldJets
import TorusDivergence

/-! The three boundary currents for the noncurvature Hamiltonian terms. -/
noncomputable section
namespace EMKG.Full.Geometry.Gowdy
open Physical Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 1300000

private def projShift (i : Axis) : V →L[ℝ] ℝ := EuclideanSpace.proj ⟨i.val+7,by omega⟩
private theorem shift_spatial (H : SpaceTime → V) (hs : ContDiff ℝ ∞ H) (i j : Axis) (z : SpaceTime) :
    spatialD (fun z => shift (H z) j) z i = shift (spatialD H z i) j := by
  let L := projShift j
  change fderiv ℝ (L ∘ H) z (direction i) = L (fderiv ℝ H z (direction i))
  rw [(L.hasFDerivAt.comp z (hs.differentiable (by simp) z).hasFDerivAt).fderiv]; rfl

private theorem component_spatial (H : SpaceTime → Plane) (hs : ContDiff ℝ ∞ H) (i : Axis) (z : SpaceTime) :
    spatialD (fun z => (H z).1) z i = (spatialD H z i).1 := by
  let L := ContinuousLinearMap.fst ℝ ℝ ℝ
  change fderiv ℝ (L ∘ H) z (direction i) = L (fderiv ℝ H z (direction i))
  rw [(L.hasFDerivAt.comp z (hs.differentiable (by simp) z).hasFDerivAt).fderiv]; rfl

theorem realPair_direction (f : S) (hs : ContDiff ℝ ∞ f) (z v : SpaceTime) :
    fderiv ℝ (fun y => (f y,(0:ℝ))) z v = (fderiv ℝ f z v,0) :=
  (line_derivative (hs.prodMk (contDiff_const (c := (0:ℝ)))) z v).unique
    ((line_derivative hs z v).prodMk (hasDerivAt_const _ (0:ℝ)))

namespace Profile
variable {κ : ℝ} (d : Profile κ)
def workFlux (H : Fields) (i : Axis) (z : SpaceTime) :=
  if i=0 then (rad z)^2*dx d.φ z*(H.φ z).1 - (2/κ)*shift (H.X z) 0
  else (-2/κ)*(dt d.u z+1/2)*shift (H.X z) i

theorem workFlux_smooth (H : Fields) (hs : ContDiff ℝ ∞ (fieldValue H)) (i : Axis) :
    ContDiff ℝ ∞ (d.workFlux H i) := by
  have b (j : Axis) : ContDiff ℝ ∞ (fun z => shift (H.X z) j) := (projShift j).contDiff.comp hs.fst.fst
  have g : ContDiff ℝ ∞ (fun z => (H.φ z).1) := hs.snd.fst.snd.fst
  unfold workFlux
  by_cases h : i=0
  · simp only [if_pos h]
    exact (((smooth_rad.pow 2).mul (smooth_dx d.smoothPhi)).mul g).sub (contDiff_const.mul (b 0))
  · simp only [if_neg h]
    exact (contDiff_const.mul ((smooth_dt d.smoothU).add contDiff_const)).mul (b i)

theorem workFlux_periodic (H : Fields) (hp : PeriodicFields H) (i : Axis) :
    FieldPeriodic (d.workFlux H i) := by
  have a : FieldPeriodic (dx d.φ) := field_derivative_periodic d.smoothPhi d.periodicPhi (direction 0)
  have b : FieldPeriodic (dt d.u) := field_derivative_periodic d.smoothU d.periodicU timeAxis
  intro t x y h
  simp only [workFlux,a t x y h,b t x y h,hp.X t x y h,hp.φ t x y h,rad]

private theorem workFlux_derivative (H : Fields) (hH : ContDiff ℝ ∞ (fieldValue H)) (i : Axis) (z : SpaceTime) :
    spatialD (d.workFlux H i) z i =
      if i=0 then (rad z)^2*dx (dx d.φ) z*(H.φ z).1 + (rad z)^2*dx d.φ z*(spatialD H.φ z 0).1 -
            (2/κ)*shift (spatialD H.X z 0) 0
      else (-2/κ)*(dt d.u z+1/2)*shift (spatialD H.X z i) i := by
  have hS (j : Axis) : ContDiff ℝ ∞ (fun z => shift (H.X z) j) := (projShift j).contDiff.comp hH.fst.fst
  have hF : ContDiff ℝ ∞ (fun z => (H.φ z).1) := hH.snd.fst.snd.fst
  have R := line_derivative smooth_rad z (direction i)
  have G := line_derivative (smooth_dx d.smoothPhi) z (direction i)
  have F := line_derivative hF z (direction i)
  have B := line_derivative (hS i) z (direction i)
  have V := line_derivative (smooth_dt d.smoothU) z (direction i)
  have h := line_derivative (d.workFlux_smooth H hH i) z (direction i)
  by_cases hi : i=0
  · subst i
    have e := ((((R.pow 2).fun_mul G).fun_mul F).fun_sub (B.const_mul (2/κ)))
    simp only [workFlux,if_true] at h
    have eq := h.unique e
    rw [if_pos rfl]
    change fderiv ℝ (d.workFlux H 0) z (direction 0) = _
    change fderiv ℝ (d.workFlux H 0) z (direction 0) = _ at eq
    rw [eq]
    simp only [Pi.pow_apply,zero_smul,add_zero,rad_direction,show (direction (0:Axis)).1=(0:ℝ) from rfl,
      mul_zero,add_zero,zero_mul]
    rw [show fderiv ℝ (fun y => shift (H.X y) 0) z (direction 0) = _ from shift_spatial _ hH.fst.fst _ _ _,
      show fderiv ℝ (fun y => (H.φ y).1) z (direction 0) = _ from component_spatial _ hH.snd.fst.snd _ _]
    simp only [zero_add,fieldValue]; rfl
  · have e := (((V.add_const (1/2:ℝ)).const_mul (-2/κ)).fun_mul B)
    simp only [workFlux,if_neg hi] at h
    have eq := h.unique e
    rw [if_neg hi]
    change fderiv ℝ (d.workFlux H i) z (direction i) = _
    change fderiv ℝ (d.workFlux H i) z (direction i) = _ at eq
    rw [eq]
    have off : fderiv ℝ (dt d.u) z (direction i) = 0 := inactive_dt d.smoothU i (fun y => d.inactiveU y i hi) z
    simp only [zero_smul,add_zero,off,mul_zero,zero_mul,zero_add]
    rw [show fderiv ℝ (fun y => shift (H.X y) i) z (direction i) = _ from shift_spatial _ hH.fst.fst _ _ _]
    rfl

theorem work_balance (hk : κ ≠ 0) (H : Fields) (hH : ContDiff ℝ ∞ (fieldValue H)) (z : SpaceTime) :
    noncurvatureWork κ (d.m z) (rad z) (dt d.u z) (dt d.φ z) (dx d.φ z) (fieldJet H z) +
      rad z/κ*dx (dx d.u) z*(q (H.X z) 1 1+q (H.X z) 2 2) =
    pointOmega (timeField d.fields z) (fieldValue H z) + ∑ i, spatialD (d.workFlux H i) z i := by
  simp only [noncurvatureWork,fieldJet,pointOmega,timeField,fieldValue,d.time_X hk,d.time_P hk,diagPack_inner,
    workFlux_derivative d H hH,Fin.sum_univ_three]
  have P : fderiv ℝ d.fields.p z timeAxis = (dt (dt d.φ) z,0) := realPair_direction _ (smooth_dt d.smoothPhi) _ _
  have F : fderiv ℝ d.fields.φ z timeAxis = (dt d.φ z,0) := realPair_direction _ d.smoothPhi _ _
  have A (i : Axis) : fderiv ℝ (d.fields.A i) z timeAxis=0 := by simp [fields,Pi.zero_def]
  have E (i : Axis) : fderiv ℝ (d.fields.E i) z timeAxis=0 := by simp [fields,Pi.zero_def]
  simp (config := {decide := true}) only [A,E,P,F,d.wave,d.time_timeU,dot,zero_mul,add_zero,
    if_true,if_false,Fin.isValue]
  have r : rad z ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hk,r]
  ring

end Profile
end EMKG.Full.Geometry.Gowdy
