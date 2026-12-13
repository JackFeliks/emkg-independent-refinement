import GaugeBareMatterRegular

/-! Periodic scalar multipliers localize the integral identity at every
space-time point, including points outside the chosen periodic cell. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical Finset
open scoped Matrix ContDiff
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 24576

open ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open scoped RealInnerProductSpace
variable {κ : ℝ} {f : Fields} {s t : Scalar}

theorem normal_scalar_probe (hk : κ ≠ 0) (e μ : ℝ)
    (hf : RegularFields f) (hp : PeriodicFields f) (S : Test s) (ps : ∀ z, 0 < s z)
    (z : SpaceTime) (u w : Plane) :
    scalarOmega (flow κ e μ (normalFrame f s) z) u w =
      scalarPair e μ f s (fun _ => u) (fun _ => w) z := by
  apply localize (scalar_omega_test κ e μ (normalFrame_regular hf S ps)
    (normalFrame_periodic hp S) u w) (scalar_probe_test e μ hf hp S u w) z.1 _ z.2
  intro b B
  have P (c : Plane) : FieldPeriodic (fun z => b z • c) :=
    fun r x y h => congrArg (· • c) (B.periodic trivial r x y h)
  have D := normal_scalar_integral hk e μ hf hp S ps (B.left.smul contDiff_const)
    (P u) (B.left.smul contDiff_const) (P w) z.1
  have L (p q : Plane) (r : ℝ) : dot p (r • q) = r * dot p q := by simp [dot]; ring
  refine Eq.trans ?_ (D.trans ?_)
  · apply congrArg (fun h => spatialIntegral h z.1)
    funext y
    change _ = scalarOmega _ (b y • u) (b y • w)
    simp only [scalarOmega,L,mul_sub]
  · apply congrArg (fun h => spatialIntegral h z.1)
    funext y
    change scalarPair e μ f s (fun y => b y • u) (fun y => b y • w) y = _
    simp only [scalarPair,L,mul_add]

theorem normal_vector_probe (hk : κ ≠ 0) (e μ : ℝ)
    (hf : RegularFields f) (hp : PeriodicFields f) (S : Test s) (ps : ∀ z, 0 < s z)
    (z : SpaceTime) (u w : Spatial) :
    vectorOmega (flow κ e μ (normalFrame f s) z) u w =
      vectorWork e f s (fun i _ => u i) (fun i _ => w i) z := by
  apply localize (vector_omega_test κ e μ (normalFrame_regular hf S ps)
    (normalFrame_periodic hp S) u w) (vector_probe_test e hf hp S u w) z.1 _ z.2
  intro b B
  have P (c : Spatial) (i : Axis) : Test (fun z => b z * c i) := B.mul (Linked.const _)
  have D := normal_vector_integral hk e μ hf hp S ps (P u) (P w) z.1
  refine Eq.trans ?_ (D.trans ?_)
  · apply congrArg (fun h => spatialIntegral h z.1)
    funext y
    simp only [vectorOmega,mul_sub,mul_sum,mul_left_comm _ (b y)]
  · apply congrArg (fun h => spatialIntegral h z.1)
    funext y
    simp only [vectorWork,mul_sum,mul_add,mul_left_comm _ (b y)]

theorem normal_scalar_flow (hk : κ ≠ 0) (e μ : ℝ)
    (hf : RegularFields f) (hp : PeriodicFields f) (S : Test s) (ps : ∀ z, 0 < s z)
    (z : SpaceTime) :
    (flow κ e μ (normalFrame f s) z).2.1.2 = (s z / vol (f.X z)) • f.p z ∧
    -(flow κ e μ (normalFrame f s) z).2.2.2 =
      s z • normalScalarEuler e μ f z - vol (f.X z) • normalPhiTerm e f z (spatialD s z) := by
  have D := normal_scalar_probe hk e μ hf hp S ps z
  constructor
  · apply Prod.ext
    · simpa [scalarOmega,scalarPair,dot] using D 0 (1,0)
    · simpa [scalarOmega,scalarPair,dot] using D 0 (0,1)
  · apply Prod.ext
    · simpa [scalarOmega,scalarPair,dot] using D (1,0) 0
    · simpa [scalarOmega,scalarPair,dot] using D (0,1) 0

theorem normal_vector_flow (hk : κ ≠ 0) (e μ : ℝ)
    (hf : RegularFields f) (hp : PeriodicFields f) (S : Test s) (ps : ∀ z, 0 < s z)
    (z : SpaceTime) (l : Axis) :
    (flow κ e μ (normalFrame f s) z).2.1.1 l = s z / vol (f.X z) * normalLowerE f z l ∧
    -(flow κ e μ (normalFrame f s) z).2.2.1 l =
      s z * vectorCoeff e f z l - vol (f.X z) *
        (∑ i, spatialD s z i * normalRaisedMagnetic f z i l) := by
  have D := normal_vector_probe hk e μ hf hp S ps z
  let c : Spatial := fun i => if i = l then 1 else 0
  constructor
  · simpa [vectorOmega,vectorWork,c,mul_ite,volume] using D 0 c
  · simpa [vectorOmega,vectorWork,c,mul_ite,volume] using D c 0

#print axioms normal_scalar_flow
#print axioms normal_vector_flow
end EMKG.Full.Geometry.Charged.Jets.ADM
