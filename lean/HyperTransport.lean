import HyperY

/-! The derivative of the low transport correction cancels the principal
curl error. The resulting equation for Y − ∂X is homogeneous transport. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Hyper
open Physical Finset Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {κ e μ : ℝ} {X : V}


variable {v : SpaceTime → State} {T : ℝ}

namespace YTransport


def fixedL : V →L[ℝ] OJet :=
  bounded {
    toFun := fixed
    map_add' := by simp [fixed]
    map_smul' := by simp [fixed] }

theorem velX_sub (κ : ℝ) (s : State) (u w : V) :
    velX κ s (u-w) = velX κ s u - velX κ s w := by
  let L := takeL.comp ((fderiv ℝ (jetFlux κ 0 0) (origin s)).comp fixedL)
  exact congrArg (fun y : Fast => y.1.1) (map_sub L u w)

theorem velX_scale (κ : ℝ) (s : State) (r : ℝ) (u : V) :
    velX κ s (r • u) = r • velX κ s u := by
  let L := takeL.comp ((fderiv ℝ (jetFlux κ 0 0) (origin s)).comp fixedL)
  exact congrArg (fun y : Fast => y.1.1) (map_smul L r u)

theorem gradVel (κ e μ : ℝ) (hv : ContDiff ℝ ∞ v)
    (hd : ∀ z, 0 < (q (v z).1.1).det) (hn : ∀ z, 0 < N (v z).1.1)
    (z : SpaceTime) (i : Axis) :
    dx (vel κ e μ v) i z = velX κ (v z) (dx (fieldX v) i z) +
      (gAction κ (v z).1.1 (spatialD v z i).2.1).1 := by
  have P := (flux_smooth κ e μ hv hd hn).differentiable (by simp) z
  have G : dx (vel κ e μ v) i z =
      (spatialD (fun w => flux κ e μ (v w)) z i).1.2.1 :=
    congrArg (fun L : SpaceTime →L[ℝ] V => L (direction i)) P.hasFDerivAt.fst.snd.fst.fderiv
  rw [G,gradX hv]
  exact congrArg (fun y : Fast => y.1.1) (high_dx_free κ e μ hv hd hn z i)

theorem grad_dtX (hv : ContDiff ℝ ∞ v)
    (hd : ∀ z, 0 < (q (v z).1.1).det) (hn : ∀ z, 0 < N (v z).1.1)
    (R : RawSystem κ e μ T v) {t : ℝ} (ht : t ∈ Set.Icc 0 T) (x : Spatial) (i : Axis) :
    dx (dt (fieldX v)) i (t,x) = dx (vel κ e μ v) i (t,x) -
      ∑ j, (dx (speedB v j) i (t,x) • err v j (t,x) + speedB v j (t,x) • dx (err v j) i (t,x)) := by
  let z := (t,x)
  have L : ContDiff ℝ ∞ (vel κ e μ v) := (flux_smooth κ e μ hv hd hn).fst.snd.fst
  have C : ContDiff ℝ ∞ (fun w => vel κ e μ v w - ∑ j, speedB v j w • err v j w) :=
    L.sub (ContDiff.sum fun j _ => (smoothB hv j).smul (smoothE hv j))
  refine (spatial_trace (smooth_dt (smoothX hv)) C (dtX hv R ht) x i).trans ?_
  apply (Gowdy.line_derivative C z (direction i)).unique
  apply (Gowdy.line_derivative L z (direction i)).fun_sub
  apply HasDerivAt.fun_sum
  intro j _
  apply ((Gowdy.line_derivative (smoothB hv j) z (direction i)).smul
    (Gowdy.line_derivative (smoothE hv j) z (direction i))).congr_deriv
  simp only [zero_smul,add_zero,z,dx,spatialD]
  abel

theorem gradErr (hv : ContDiff ℝ ∞ v) (i j : Axis) (z : SpaceTime) :
    dx (err v j) i z = dx (fieldY v j) i z - dx (dx (fieldX v) j) i z :=
  (Gowdy.line_derivative (smoothE hv j) z (direction i)).unique
    ((Gowdy.line_derivative (smoothY hv j) z (direction i)).fun_sub
      (Gowdy.line_derivative (smooth_dx (smoothX hv) j) z (direction i)))

theorem dtErr (hv : ContDiff ℝ ∞ v) (i : Axis) (z : SpaceTime) :
    dt (err v i) z = dt (fieldY v i) z - dx (dt (fieldX v)) i z := by
  rw [← dt_dx (smoothX hv)]
  exact (Gowdy.line_derivative (smoothE hv i) z timeAxis).unique
    ((Gowdy.line_derivative (smoothY hv i) z timeAxis).fun_sub
      (Gowdy.line_derivative (smooth_dx (smoothX hv) i) z timeAxis))

abbrev Grad := Axis → V
def error (v : SpaceTime → State) (z : SpaceTime) : Grad := fun i => err v i z

def reaction (κ : ℝ) (v : SpaceTime → State) (z : SpaceTime) (u : Grad) (i : Axis) :=
  velX κ (v z) (u i) + ∑ j, dx (speedB v j) i z • u j

theorem transport (hk : κ ≠ 0) (hv : ContDiff ℝ ∞ v)
    (hq : ∀ z, (q (v z).1.1).PosDef) (hn : ∀ z, 0 < N (v z).1.1)
    (R : RawSystem κ e μ T v) {t : ℝ} (ht : t ∈ Set.Icc 0 T) (x : Spatial) (i : Axis) :
    dt (err v i) (t,x) =
      reaction κ v (t,x) (error v (t,x)) i +
      ∑ j, speedB v j (t,x) • dx (err v i) j (t,x) := by
  have hd := fun z => (hq z).det_pos
  have U : velX κ (v (t,x)) (err v i (t,x)) =
      velX κ (v (t,x)) (fieldY v i (t,x)) - velX κ (v (t,x)) (dx (fieldX v) i (t,x)) :=
    velX_sub κ _ _ _
  rw [dtErr hv,dtY hk hv hq hn R ht,grad_dtX hv hd hn R ht,gradVel κ e μ hv hd hn]
  have F (j : Axis) : dx (dx (fieldX v) j) i (t,x) = dx (dx (fieldX v) i) j (t,x) :=
    mixed_derivative (smoothX hv) i j (t,x)
  simp only [reaction,error,U,gradErr hv,F,smul_sub,sum_add_distrib,sum_sub_distrib]
  abel

#print axioms transport
end YTransport
end EMKG.Full.Geometry.Charged.Jets.Hyper
