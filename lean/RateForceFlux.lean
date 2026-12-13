import RateForceBase
import PhysicalBlocks
import HomogeneousLaw

/-! The metric-gradient test of the gravitational flux vanishes on the
flat charged slice. Its spatial derivative is taken after this identity,
so the shift flux is retained in the other slots. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000

namespace Force
variable {f : Fields}

theorem transport_zero (X P : V) (Y : Axis → V) (sx : shift X = 0)
    (sy : ∀ i, shift (Y i) = 0) : transport X P Y = 0 := by
  simp [transport,sx,sy]

theorem driver_zero (X P : V) (Y : Axis → V) (hn : N P = 0) (hs : shift P = 0) :
    driver 1 X P Y = 0 := by
  simp [driver,hn,hs]

theorem curvature_zero (X : V) : curvature 1 X 0 = 0 := by
  simpa only [zero_smul,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul] using
    curvature_scale 0 1 X 0

private def yDir (i : Axis) (W : V) : OJet := ((0,0,Pi.single i W,0),0)

private theorem y_curve (h : Primary.Slice f) (z : SpaceTime)
    (i : Axis) (W : V) (hs : shift W = 0) (r : ℝ) :
    continuumDensity 1 2 1 (fieldJet f z + r • yDir i W) =
      continuumDensity 1 2 1 (fieldJet f z) + r^2 * curvature 1 (f.X z) (Pi.single i W) := by
  have E (j : Axis) : shift ((r • Pi.single i W : Axis → V) j) = 0 := by
    funext a
    by_cases hj : j = i
    · subst j
      simp only [Pi.smul_apply,Pi.single_eq_same]
      change r * shift W a = _
      rw [hs]; simp
    · simp [Pi.single_eq_of_ne hj,shift]
  have Z (j : Axis) : shift ((0 : Axis → V) j) = 0 := rfl
  have T := transport_zero (f.X z) (f.P z) _ (h.shiftX z) E
  have S := transport_zero (f.X z) (f.P z) _ (h.shiftX z) Z
  have D (Y : Axis → V) := driver_zero (f.X z) (f.P z) Y (h.zero z).1 (funext (h.zero z).2)
  simp only [continuumDensity,yDir,fieldJet,h.grad,Prod.smul_mk,Prod.fst_add,Prod.snd_add,
    smul_zero,add_zero,zero_add,T,S,D,curvature_zero,curvature_scale]
  ring

private theorem y_inner (hf : RegularFields f) (h : Primary.Slice f)
    (z : SpaceTime) (i : Axis) (W : V) (hs : shift W = 0) :
    ⟪(continuumFlux 1 2 1 f z).1.2.2.1 i,W⟫ = 0 := by
  let J := fieldJet f z
  let g := continuumFlux 1 2 1 f z
  have F := homogeneous_line_change _ J (yDir i W)
    ((continuumDensity_smooth 1 2 1 f hf z).differentiableAt (by simp))
  have p := represent_pair (fderiv ℝ (continuumDensity 1 2 1) J) (yDir i W)
  have D : HasDerivAt (fun r : ℝ => continuumDensity 1 2 1 (J+r • yDir i W)) 0 0 := by
    unfold J
    simp_rw [y_curve h z i W hs]
    simpa using ((((hasDerivAt_id' (0:ℝ)).pow 2).mul_const
      (curvature 1 (f.X z) (Pi.single i W))).const_add (continuumDensity 1 2 1 (fieldJet f z)))
  have E : odot g (yDir i W) = ⟪g.1.2.2.1 i,W⟫ := by
    simp [odot,yDir,dot,Pi.single_apply,apply_ite]
  exact E.symm.trans (p.trans (F.unique D))

theorem divergence_zero (hf : RegularFields f) (h : Primary.Slice f)
    (z : SpaceTime) (W : V) (hs : shift W = 0) :
    ⟪∑ i, (spatialD (continuumFlux 1 2 1 f) z i).1.2.2.1 i,W⟫ = 0 := by
  rw [sum_inner]
  apply Finset.sum_eq_zero
  intro i _
  have K := Gowdy.line_derivative (continuumFlux_smooth 1 2 1 f hf) z (direction i)
  have E := (hasDerivAt_pi.mp K.fst.snd.snd.fst i).inner ℝ
    (hasDerivAt_const (0:ℝ) W)
  simp only [y_inner hf h _ i W hs,inner_zero_right,zero_add] at E
  exact E.unique (hasDerivAt_const _ _)

#print axioms divergence_zero
end Force
end EMKG.Full.Geometry.Charged.Jets.ADM
