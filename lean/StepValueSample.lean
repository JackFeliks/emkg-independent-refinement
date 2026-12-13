import BracketPhysical
import GaugeBareSmeared
import OrientedVariation

/-! The exact finite Hamiltonian is the mean of its two oriented values.
Each local mean is even in the signed separation before quadrature. -/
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


namespace Value
open PairRule

def oriented (κ e μ : ℝ) (f : Fields) (p : SignedPoint) :=
  oDensity κ e μ p.1 (oProfile f p)

theorem oriented_smooth (κ e μ : ℝ) (hf : RegularFields f) :
    ContDiff ℝ ∞ (oriented κ e μ f) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  let j := oProfile f
  have hj : ContDiffAt ℝ ∞ j p := (oProfile_smooth f hf).contDiffAt
  have a := hj.fst.fst
  have hd : 0 < (q (j p).1.1).det := hf.det p.2
  have hn : 0 < N (j p).1.1 := hf.lapse p.2
  exact (gravity_contDiffAt κ a hj.fst.snd.fst hj.fst.snd.snd.fst hj.fst.snd.snd.snd hd hn).add
    (MatterLift.orientedEnergy_contDiffAt e μ (q := fun z => q (j z).1.1)
      (inv := fun z => inv (j z).1.1) (β := fun z => shift (j z).1.1)
      contDiffAt_fst (cd_q a) (cd_inv a hd) (cd_vol a hd) (cd_N a) (cd_shift a)
      hj.snd.fst.fst hj.snd.fst.snd hj.snd.snd (Real.sqrt_pos.mpr hd))

def mean (κ e μ : ℝ) (f : Fields) (p : ℝ × ProfilePoint) :=
  (oriented κ e μ f (p.1,p.2.1,p.2.2.2) + oriented κ e μ f (-p.1,p.2.1,p.2.2.2)) / 2

theorem mean_smooth (κ e μ : ℝ) (hf : RegularFields f) :
    ContDiff ℝ ∞ (mean κ e μ f) := by
  have H := oriented_smooth κ e μ hf
  exact ((H.comp (contDiff_fst.prodMk (contDiff_snd.fst.prodMk contDiff_snd.snd.snd))).add
    (H.comp (contDiff_fst.neg.prodMk (contDiff_snd.fst.prodMk contDiff_snd.snd.snd)))).div_const _

theorem mean_zero (κ e μ : ℝ) (hf : RegularFields f) (p : ProfilePoint) :
    mean κ e μ f (0,p) = continuumDensity κ e μ (fieldJet f (p.1,p.2.2)) := by
  simp only [mean,oriented,neg_zero,density_zero,Function.comp_apply,observation_zero f hf]
  ring

theorem H_sample (κ μ : ℝ) (he : e ≠ 0) (hf : RegularFields f) (hp : PeriodicFields f)
    (n : ℕ) (t : ℝ) :
    Full.H (moves n) (spacing n) κ e μ (samplePhase f n t) =
      ∑ x, mean κ e μ f (spacing n,sampleAt n t x) := by
  rw [H_oriented _ _ _ _ _ (dh n).ne' he,orientedSum,orientedSum,← sum_add_distrib,sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [oProfile_sample f hf hp,oProfile_sample f hf hp]
  rfl

theorem sample_rate (κ μ τ : ℝ) (he : e ≠ 0) (hf : RegularFields f) (hp : PeriodicFields f) :
    Rate τ (fun n t => spacing n^3 * Full.H (moves n) (spacing n) κ e μ (samplePhase f n t)
      - continuumH κ e μ f t) := by
  have F := density_test κ e μ hf hp
  obtain ⟨B,b,H⟩ := shifted_rule F.left (F.periodic trivial) τ
  obtain ⟨A,a,P⟩ := even_estimate (mean_smooth κ e μ hf)
    (by intro s p; simp [mean,add_comm]) τ
  refine ⟨(2*π)^3*A + B,by positivity,?_⟩
  filter_upwards [spacing_limit.eventually (gt_mem_nhds zero_lt_one)] with n hn
  intro t ht
  have E := H n t ht 0 rfl
  simp only [nodeSum,add_zero] at E
  let d := fun x : Grid n => mean κ e μ f (spacing n,sampleAt n t x)
  let g := fun x : Grid n => continuumDensity κ e μ (fieldJet f (t,location n x))
  have D (x : Grid n) : |d x - g x| ≤ A * spacing n ^ 2 := by
    have Q := P _ (dh n).le hn.le (sampleAt n t x)
      ⟨ht,⟨(dh n).le,hn.le⟩,location_box n x⟩
    rw [mean_zero κ e μ hf] at Q
    exact Q
  rw [H_sample κ μ he hf hp,add_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add (summed_error d g A D) E)

#print axioms sample_rate
end Value
end EMKG.Full.Algebra
