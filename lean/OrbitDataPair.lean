import GaugeCovResponse
import GaugeFinishTangent
import GaugeSplit

/-! Continuum bracket of two independent lapse-shift pairs. The gravitational
Hamiltonian and momentum constraints are left off shell until the final
corollary. Gauss is imposed on the specified slice. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Set Physical ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {κ e μ T : ℝ} {f : Fields} {s r : Scalar} {b c : Axis → Scalar}

theorem flow_frame_periodic (κ e μ : ℝ) (hf : RegularFields f) (hp : PeriodicFields f)
    (S : Test s) (B : ∀ i, Test (b i)) (ps : ∀ z, 0 < s z) :
    FieldPeriodic (flow κ e μ (frame f s b)) := by
  have R := frame_regular hf S.left (fun i => (B i).left) ps
  have P := frame_periodic hp (S.periodic trivial) (fun i => (B i).periodic trivial)
  exact euler_periodic (continuumFlux_smooth κ e μ _ R)
    (continuumFlux_periodic κ e μ _ R P)

theorem pure_vs_frame (hk : κ ≠ 0) (e μ : ℝ) (hf : RegularFields f) (hp : PeriodicFields f)
    (S : Test s) (R : Test r) (C : ∀ i, Test (c i)) (ps : ∀ z, 0 < s z)
    (pr : ∀ z, 0 < r z) (t : ℝ) (G : ∀ x, continuumGauss e f (t,x) = 0) :
    symp (pureFlow κ e μ f s) (flow κ e μ (frame f r c)) t =
      spatialIntegral (normalCurrent κ e f s r) t -
        ∑ j, spatialIntegral (fun z => dx s j z * (c j z * H κ e μ f z)) t := by
  have A : ContDiff ℝ ∞ (pureFlow κ e μ f s) :=
    flow_smooth κ e μ (normalFrame_regular hf S ps)
  have J (j : Axis) :
      symp (lieVelocity e f j (c j)) (pureFlow κ e μ f s) t =
      spatialIntegral (fun z => dx s j z * (c j z * H κ e μ f z)) t := by
    rw [symp_flip,mixed hk e μ hf hp S (C j) ps j t G,neg_neg]
  rw [symp_flip,flow_split hk e μ hf hp R C pr A (pure_flow_periodic κ e μ hf hp S ps),
    symp_flip (pureFlow κ e μ f r),normal_normal hk e μ hf hp S R ps pr t
    (ricci_vacuum κ hf hp S R t)]
  simp only [J]
  ring

theorem lie_vs_frame (hk : κ ≠ 0) (e μ : ℝ) (hf : RegularFields f) (hp : PeriodicFields f)
    (i : Axis) (S : Test s) (R : Test r) (C : ∀ i, Test (c i))
    (pr : ∀ z, 0 < r z) (t : ℝ) (G : ∀ x, continuumGauss e f (t,x) = 0) :
    symp (lieVelocity e f i s) (flow κ e μ (frame f r c)) t =
      spatialIntegral (fun z => dx r i z * (s z * H κ e μ f z)) t +
        ∑ j, spatialIntegral (fun z =>
          s z * dx (c j) i z * M κ e f j z - c j z * dx s j z * M κ e f i z) t := by
  have J (j : Axis) :
      symp (lieVelocity e f j (c j)) (lieVelocity e f i s) t =
        -spatialIntegral (fun z =>
          s z * dx (c j) i z * M κ e f j z - c j z * dx s j z * M κ e f i z) t := by
    rw [symp_flip]
    simp only [symp,lie_part]
    exact congrArg Neg.neg (lie_lie hk e hf hp i j S (C j) t G)
  rw [symp_flip,flow_split hk e μ hf hp R C pr (lieVelocity_smooth e hf i S)
    (lieVelocity_periodic e hf hp i S),mixed hk e μ hf hp R S pr i t G]
  simp only [J,Finset.sum_neg_distrib]
  ring

theorem frame_pair (hk : κ ≠ 0) (e μ : ℝ) (hf : RegularFields f) (hp : PeriodicFields f)
    (S : Test s) (B : ∀ i, Test (b i)) (R : Test r) (C : ∀ i, Test (c i))
    (ps : ∀ z, 0 < s z) (pr : ∀ z, 0 < r z) (t : ℝ) (G : ∀ x, continuumGauss e f (t,x) = 0) :
    symp (flow κ e μ (frame f s b)) (flow κ e μ (frame f r c)) t =
      spatialIntegral (normalCurrent κ e f s r) t -
        (∑ j, spatialIntegral (fun z => dx s j z * (c j z * H κ e μ f z)) t) +
      ∑ i, (spatialIntegral (fun z => dx r i z * (b i z * H κ e μ f z)) t +
        ∑ j, spatialIntegral (fun z => b i z * dx (c j) i z * M κ e f j z -
          c j z * dx (b i) j z * M κ e f i z) t) := by
  have A := flow_smooth κ e μ (frame_regular hf R.left (fun i => (C i).left) pr)
  have P := flow_frame_periodic κ e μ hf hp R C pr
  rw [flow_split hk e μ hf hp S B ps A P,pure_vs_frame hk e μ hf hp S R C ps pr t G]
  simp only [fun i => lie_vs_frame hk e μ hf hp i (B i) R C pr t G]

theorem frame_pair_zero (hk : κ ≠ 0) (e μ : ℝ) (hf : RegularFields f) (hp : PeriodicFields f)
    (S : Test s) (B : ∀ i, Test (b i)) (R : Test r) (C : ∀ i, Test (c i))
    (ps : ∀ z, 0 < s z) (pr : ∀ z, 0 < r z) (t : ℝ)
    (P : ∀ x, gravityZero κ e μ f (t,x)) (G : ∀ x, continuumGauss e f (t,x) = 0) :
    symp (flow κ e μ (frame f s b)) (flow κ e μ (frame f r c)) t = 0 := by
  rw [frame_pair hk e μ hf hp S B R C ps pr t G]
  have L (x : Spatial) : H κ e μ f (t,x) = 0 := by rw [H,(P x).1,mul_zero]
  have K (x : Spatial) (j : Axis) : M κ e f j (t,x) = 0 := by rw [M,(P x).2 j,mul_zero]
  simp [spatialIntegral,normalCurrent,raised,L,K]

#print axioms frame_pair
#print axioms frame_pair_zero
end EMKG.Full.Geometry.Charged.Jets.ADM
