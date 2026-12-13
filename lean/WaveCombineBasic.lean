import WaveCombineCalc
import GaugeMetricCurrent

/-! Zeroth-order primary expressions stay lower order under one derivative.
The full driver source contains only these zeroth-order expressions. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

open Set Finset Filter
variable {κ e μ T : ℝ} {f : Fields} {u v c : Scalar}


namespace WCalc
structure Basic (f : Fields) (u : Scalar) : Prop where
  reg : ContDiff ℝ ∞ u
  val : Lower f u
  space : ∀ i, Lower f (dx u i)
  speed : Lower f (adv f u)

theorem Basic.primary (hf : RegularFields f) (a : Option Axis) : Basic f (prim f a) := by
  refine ⟨?_,.val _,.space _,.speed _⟩
  cases a with
  | none => exact πN_smooth hf
  | some i => exact πB_smooth hf i

theorem Basic.add (h : Basic f u) (k : Basic f v) : Basic f (fun z => u z + v z) := by
  refine ⟨h.reg.add k.reg,h.val.add k.val,fun i => ?_,?_⟩
  · rw [show dx (fun z => u z + v z) i = fun z => dx u i z+dx v i z from
      funext (sum_dx h.reg k.reg i)]
    exact (h.space i).add (k.space i)
  · rw [show adv f (fun z => u z + v z) = fun z => adv f u z+adv f v z from
      funext (WCalc.add f h.reg k.reg)]
    exact h.speed.add k.speed

theorem Basic.sub (h : Basic f u) (k : Basic f v) : Basic f (fun z => u z - v z) := by
  refine ⟨h.reg.sub k.reg,h.val.sub k.val,fun i => ?_,?_⟩
  · rw [show dx (fun z => u z - v z) i = fun z => dx u i z-dx v i z from
      funext (RicciCalc.derivative_sub h.reg k.reg i)]
    exact (h.space i).sub (k.space i)
  · rw [show adv f (fun z => u z - v z) = fun z => adv f u z-adv f v z from
      funext (WCalc.sub f h.reg k.reg)]
    exact h.speed.sub k.speed

theorem Basic.mul (hf : RegularFields f) (hc : ContDiff ℝ ∞ c) (h : Basic f u) :
    Basic f (fun z => c z*u z) := by
  refine ⟨hc.mul h.reg,Lower.mul hc h.val,fun i => ?_,?_⟩
  · rw [show dx (fun z => c z*u z) i = fun z => dx c i z*u z+c z*dx u i z from
      funext (product_dx hc h.reg i)]
    exact .add (.mul (smooth_dx hc i) h.val) (.mul hc (h.space i))
  · rw [show adv f (fun z => c z*u z) = fun z => adv f c z*u z+c z*adv f u z from
      funext (WCalc.mul f hc h.reg)]
    exact .add (.mul (smooth hf hc) h.val) (.mul hc h.speed)

theorem Basic.sum {w : Axis → Scalar} (h : ∀ i, Basic f (w i)) :
    Basic f (fun z => ∑ i, w i z) := by
  simp only [Fin.sum_univ_three]
  exact ((h 0).add (h 1)).add (h 2)

private theorem coefficients (κ : ℝ) (hf : RegularFields f) :
    ContDiff ℝ ∞ (fun z => driverNN κ (f.X z) (f.P z)) ∧
    ∀ i, ContDiff ℝ ∞ (fun z => driverNB κ (f.X z) (f.P z) (spatialD f.X z) i) := by
  have Q (i j : Axis) : ContDiff ℝ ∞ (fun z => q (f.X z) i j) :=
    contDiff_iff_contDiffAt.mpr fun _ => cd_q hf.X.contDiffAt i j
  have P (i j : Axis) : ContDiff ℝ ∞ (fun z => q (f.P z) i j) :=
    contDiff_iff_contDiffAt.mpr fun _ => cd_q hf.P.contDiffAt i j
  have I (i j : Axis) : ContDiff ℝ ∞ (fun z => inv (f.X z) i j) :=
    contDiff_iff_contDiffAt.mpr fun z => cd_inv hf.X.contDiffAt (hf.det z) i j
  have Y (a i j : Axis) : ContDiff ℝ ∞ (fun z => q (spatialD f.X z a) i j) :=
    contDiff_iff_contDiffAt.mpr fun _ => cd_q (smooth_dx hf.X a).contDiffAt i j
  have D (a : Axis) : ContDiff ℝ ∞ (fun z => N (spatialD f.X z a)) :=
    contDiff_iff_contDiffAt.mpr fun _ => cd_N (smooth_dx hf.X a).contDiffAt
  have G (a i j : Axis) : ContDiff ℝ ∞ (fun z => gamma (f.X z) (spatialD f.X z) a i j) := by
    unfold gamma
    fun_prop
  have trP : ContDiff ℝ ∞ (fun z => tr (f.X z) (f.P z)) := by
    unfold tr mix
    fun_prop
  have v (z : SpaceTime) : 0 < vol (f.X z) := Real.sqrt_pos.mpr (hf.det z)
  have V₀ := volume_smooth hf
  have N₀ := lapse_smooth hf
  have A := πN_smooth hf
  have B := πB_smooth hf
  unfold volume at V₀
  unfold lapse at N₀
  unfold πN at A
  unfold πB at B
  unfold driverNN driverNB
  constructor
  · fun_prop (disch := intro z; have := v z; positivity)
  · intro i
    fun_prop (disch := intro z; have := v z; positivity)


theorem source_basic (κ : ℝ) (hf : RegularFields f) : Basic f (driveSource κ f) := by
  obtain ⟨A,B⟩ := coefficients κ hf
  exact (Basic.mul hf A (Basic.primary hf none)).add
    (Basic.sum (w:=fun i z => driverNB κ (f.X z) (f.P z) (spatialD f.X z) i * πB f i z)
      (fun i => Basic.mul hf (B i) (Basic.primary hf (some i))))

def weight (f : Fields) (i j : Axis) : Scalar := fun z => lapse f z * inv (f.X z) i j

theorem weight_reg (hf : RegularFields f) (i j : Axis) : ContDiff ℝ ∞ (weight f i j) :=
  (lapse_smooth hf).mul (Cov.ys hf i j)

def drift (f : Fields) (v : Axis → Scalar) : Scalar :=
  fun z => ∑ i, ∑ j, weight f i j z * dx (v j) i z

theorem drift_reg (hf : RegularFields f) {w : Axis → Scalar} (hw : ∀ i, ContDiff ℝ ∞ (w i)) :
    ContDiff ℝ ∞ (drift f w) := ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
  (weight_reg hf i j).mul (smooth_dx (hw j) i)

theorem drift_lower (hf : RegularFields f) : Lower f (drift f (πB f)) :=
  Lower.sum (w:=fun i z => ∑ j, weight f i j z * dx (πB f j) i z) fun i =>
    Lower.sum (w:=fun j z => weight f i j z * dx (πB f j) i z)
      fun j => .mul (weight_reg hf i j) (.space (some j) i)

def shiftTail (f : Fields) (j : Axis) : Scalar := fun z =>
  -(dx (lapse f) j z)*πN f z +
    ∑ i, (-(dx (beta f i) j z)*πB f i z + dx (beta f i) i z*πB f j z)

def lapseTail (κ : ℝ) (f : Fields) : Scalar := fun z =>
  (∑ i, (dx (beta f i) i z*πN f z - ∑ j, dx (weight f i j) i z*πB f j z)) -
    driveSource κ f z

theorem shift_basic (hf : RegularFields f) (j : Axis) : Basic f (shiftTail f j) := by
  refine Basic.add (.mul hf (smooth_dx (lapse_smooth hf) j).neg (.primary hf none)) ?_
  apply Basic.sum (w:=fun i z => -(dx (beta f i) j z)*πB f i z + dx (beta f i) i z*πB f j z)
  intro i
  exact .add (.mul hf (smooth_dx (beta_smooth hf i) j).neg (.primary hf (some i)))
    (.mul hf (smooth_dx (beta_smooth hf i) i) (.primary hf (some j)))

theorem lapse_basic (κ : ℝ) (hf : RegularFields f) : Basic f (lapseTail κ f) := by
  refine Basic.sub ?_ (source_basic κ hf)
  apply Basic.sum (w:=fun i z => dx (beta f i) i z*πN f z - ∑ j, dx (weight f i j) i z*πB f j z)
  intro i
  refine Basic.sub (.mul hf (smooth_dx (beta_smooth hf i) i) (.primary hf none)) ?_
  exact Basic.sum (w:=fun j z => dx (weight f i j) i z*πB f j z)
    fun j => .mul hf (smooth_dx (weight_reg hf i j) i) (.primary hf (some j))

end WCalc
#print axioms WCalc.lapse_basic
end EMKG.Full.Geometry.Charged.Jets.ADM
