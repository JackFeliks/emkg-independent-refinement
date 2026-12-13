import StepValuePotential
import StepValueTube
import StepValueSample
import BracketSigned

/-! The exact physical smeared Hamiltonian values along the comparison
family converge to their ADM integrals. Signed tests are allowed. -/
noncomputable section
namespace EMKG.Full.Algebra
open Finset Filter Set Physical Relative Repair.Midpoint Repair.Midpoint.Gauge
open scoped RealInnerProductSpace ContDiff Topology Real
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 24576
variable {G : Type} [Fintype G] {T : Shifts G} {h : ℝ}
open Geometry Geometry.Charged Geometry.Charged.Jets Geometry.Charged.Jets.ADM
open Geometry.Gowdy
variable {κ e μ τ : ℝ} {f : Fields} {s : Scalar} {b : Axis → Scalar}
open PreQ Metric ConstraintContact
variable {C : ℝ} {u : ∀ n : ℕ, ℝ → Phase (Grid n)}


def Values (τ : ℝ) (u : ∀ n : ℕ, ℝ → Phase (Grid n)) (F : Observable) (J : ℝ → ℝ) :=
  Rate τ (fun n t => spacing n^3 * F n t (u n t) - J t)

def smearing (κ e μ : ℝ) (a : Smear) (f : Fields) : Scalar :=
  fun z => a.lapse z * ADM.H κ e μ f z +
    ∑ i, a.shift i z * M κ e f i z

theorem smearing_continuous (κ e μ : ℝ) (a : Smear) (hf : RegularFields f) :
    Continuous (smearing κ e μ a f) :=
  (a.good.left.continuous.mul (H_smooth κ e μ hf).continuous).add
    (continuous_finsetSum _ fun i _ =>
      (a.space i).left.continuous.mul (M_smooth κ e hf i).continuous)

theorem smearing_eq (hk : κ ≠ 0) (e μ : ℝ) (a : Smear) (hf : RegularFields f)
    (hp : PeriodicFields f) (t : ℝ) :
    continuumH κ e μ (recast a f) t = spatialIntegral (smearing κ e μ a f) t := by
  rw [bare_integrated hk e μ (recast_regular a hf) (recast_periodic a hp) (frame_primary _ _ _)]
  simp only [recast,frame_H,frame_M,frame_shift]
  rfl

theorem physical_value (hk : κ ≠ 0) (he : e ≠ 0) (μ : ℝ) (a : Smear)
    (hf : RegularFields f) (hp : PeriodicFields f) (cl : Close f τ C u) :
    Values τ u (phys κ e μ a) (spatialIntegral (smearing κ e μ a f)) := by
  obtain ⟨A,hA,U⟩ := gen_accuracy κ μ he a hf hp cl
  obtain ⟨B,hB,V⟩ := Value.sample_rate κ μ τ he (recast_regular a hf) (recast_periodic a hp)
  obtain ⟨P,hP,W⟩ := potential_value κ a hf hp cl
  refine ⟨A+B+P,by positivity,?_⟩
  filter_upwards [U,V,W] with n q r s
  intro t ht
  rw [← smearing_eq hk e μ a hf hp t,phys,mul_sub,sub_right_comm,add_mul,add_mul]
  exact (abs_sub _ _).trans (add_le_add
    ((abs_sub_le _ _ _).trans (add_le_add (q t ht) (r t ht))) (s t ht))

theorem Values.sub {F G : Observable} {J K : Scalar} (h : Values τ u F (spatialIntegral J))
    (k : Values τ u G (spatialIntegral K)) (hj : Continuous J) (hk : Continuous K) :
    Values τ u (fun n t y => F n t y - G n t y) (spatialIntegral (fun z => J z - K z)) := by
  obtain ⟨A,hA,U⟩ := h
  obtain ⟨B,hB,V⟩ := k
  refine ⟨A+B,by positivity,?_⟩
  filter_upwards [U,V] with n x y
  intro t ht
  rw [mul_sub,spatialIntegral_sub hj hk,sub_sub_sub_comm,add_mul]
  exact (abs_sub _ _).trans (add_le_add (x t ht) (y t ht))

theorem hh_value (hk : κ ≠ 0) (he : e ≠ 0) (μ : ℝ) (S : Test s)
    (hf : RegularFields f) (hp : PeriodicFields f) (cl : Close f τ C u) :
    Values τ u (hhGen κ e μ S) (spatialIntegral (fun z => s z * ADM.H κ e μ f z)) := by
  have E := (physical_value hk he μ (up S) hf hp cl).sub
    (physical_value hk he μ (down S) hf hp cl)
    (smearing_continuous _ _ _ _ hf) (smearing_continuous _ _ _ _ hf)
  have D (z : SpaceTime) : smearing κ e μ (up S) f z - smearing κ e μ (down S) f z =
      s z * ADM.H κ e μ f z := by
    simp [smearing,up,down,useFrame,Smearing.high,Smearing.low]
    ring
  simp only [D] at E
  exact E

theorem cc_value (hk : κ ≠ 0) (he : e ≠ 0) (μ : ℝ) (B : ∀ i, Test (b i))
    (hf : RegularFields f) (hp : PeriodicFields f) (cl : Close f τ C u) :
    Values τ u (ccGen κ e μ B) (spatialIntegral (fun z => ∑ i, b i z * M κ e f i z)) := by
  have E := (physical_value hk he μ (spatial B) hf hp cl).sub
    (physical_value hk he μ unitFrame hf hp cl)
    (smearing_continuous _ _ _ _ hf) (smearing_continuous _ _ _ _ hf)
  have D (z : SpaceTime) : smearing κ e μ (spatial B) f z - smearing κ e μ unitFrame f z =
      ∑ i, b i z * M κ e f i z := by
    simp [smearing,spatial,unitFrame,useFrame,Smearing.unit]
  simp only [D] at E
  exact E

#print axioms physical_value
#print axioms hh_value
#print axioms cc_value
end EMKG.Full.Algebra
