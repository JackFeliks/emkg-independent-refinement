import WaveRegular

/-! Extract the four multipliers of the actual gauge driver before
differentiation. The coefficients themselves can contain primary momenta. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Set Filter Physical Repair.Midpoint Repair.Midpoint.Gauge
open scoped ContDiff Topology Matrix
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

namespace ADM
open ConstraintContact
variable {κ e μ T : ℝ} {f : Fields}

open Gowdy

open scoped RealInnerProductSpace
variable {s : Scalar} {b : Axis → Scalar}


namespace DriverWave
abbrev GPoint := V × V × (Axis → V)

def jetG (f : Fields) (z : SpaceTime) : GPoint := (f.X z, f.P z, spatialD f.X z)

def factor (κ : ℝ) (X : V) := -κ * N X ^ 2 / (2 * vol X)

def coeff (κ : ℝ) (a : Option Axis) (j : GPoint) : ℝ :=
  let X := j.1
  let P := j.2.1
  let Y := j.2.2
  match a with
  | none => (∑ i, shift X i * N (Y i)) - κ * N X ^ 2 / (2 * vol X) * tr X P +
      κ * N X ^ 3 / (8 * vol X) * N P
  | some i => (∑ j, shift X j * shift (Y j) i) +
      N X ^ 2 * (∑ j, ∑ k, inv X j k * gamma X Y i j k) -
      N X * (∑ j, inv X i j * N (Y j)) -
      κ * N X ^ 3 / (2 * vol X) * ∑ j, inv X i j * shift P j

def coeffD (κ : ℝ) (f : Fields) (a : Option Axis) (z : SpaceTime) :=
  fderiv ℝ (coeff κ a) (jetG f z)

theorem coeff_smooth (κ : ℝ) (a : Option Axis) (p : GPoint) (hd : 0 < (q p.1).det) :
    ContDiffAt ℝ ∞ (coeff κ a) p := by
  have hx : ContDiffAt ℝ ∞ (fun t : GPoint => t.1) p := contDiffAt_fst
  have hp : ContDiffAt ℝ ∞ (fun t : GPoint => t.2.1) p := contDiffAt_snd.fst
  have hy : ContDiffAt ℝ ∞ (fun t : GPoint => t.2.2) p := contDiffAt_snd.snd
  have hq := cd_q hx
  have hi := cd_inv hx hd
  have hv := cd_vol hx hd
  have hN := cd_N hx
  have hβ := cd_shift hx
  have hπ := cd_q hp
  have hs := cd_N hp
  have hr := cd_shift hp
  have hyq (a : Axis) := cd_q (contDiffAt_pi.mp hy a)
  have hyN (a : Axis) := cd_N (contDiffAt_pi.mp hy a)
  have hyβ (a : Axis) := cd_shift (contDiffAt_pi.mp hy a)
  have hm (i j : Axis) : ContDiffAt ℝ ∞ (fun t : GPoint => mix t.1 t.2.1 i j) p := by
    unfold mix
    fun_prop
  have ht : ContDiffAt ℝ ∞ (fun t : GPoint => tr t.1 t.2.1) p := by
    unfold tr
    fun_prop
  have hg (a i j : Axis) :
      ContDiffAt ℝ ∞ (fun t : GPoint => Physical.gamma t.1 t.2.2 a i j) p := by
    unfold Physical.gamma
    fun_prop
  have pos : 0 < vol p.1 := Real.sqrt_pos.mpr hd
  cases a <;> unfold coeff <;> dsimp only <;> fun_prop (disch := positivity)

theorem coeffD_test (κ : ℝ) (hf : RegularFields f) (hp : PeriodicFields f)
    (a : Option Axis) (w : GPoint) : Test (fun z => coeffD κ f a z w) := by
  have J : ContDiff ℝ ∞ (jetG f) :=
    hf.X.prodMk (hf.P.prodMk (contDiff_pi.mpr fun i => smooth_dx hf.X i))
  have p : FieldPeriodic (jetG f) := by
    intro t x y r
    have D : spatialD f.X (t,x) = spatialD f.X (t,y) :=
      funext fun i => field_derivative_periodic hf.X hp.X (direction i) t x y r
    simp only [jetG,hp.X t x y r,hp.P t x y r,D]
  apply test
  · apply contDiff_iff_contDiffAt.mpr
    intro z
    exact (((coeff_smooth κ a (jetG f z) (hf.det z)).fderiv_right (m:=∞) (by simp)).comp z
      J.contDiffAt).clm_apply contDiffAt_const
  · intro t x y r
    unfold coeffD
    simp only [p t x y r]

#print axioms coeffD_test

end DriverWave

end ADM

end EMKG.Full.Geometry.Charged.Jets
