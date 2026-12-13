import FrameInverse

/-! Conservative and covariant equations are equivalent for the actual
moving Lorentz chart. Parallel inverse, torsion and volume trace are derived. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
open Physical Set Subsidiary ConstraintContact
open scoped Matrix ContDiff Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576
variable {κ e μ T : ℝ} {f : Fields}

theorem raised_derivative {Γ : Index → EndField} {Q : EndField}
    (hq : smoothEnd Q) (hc : ParallelInverse Γ Q)
    {w : OneForm} (hw : ∀ a, ContDiff ℝ ∞ (w a)) (i a : Index) (z : SpaceTime) :
    coordD i (raiseOne Q w a) z + (∑ k, Γ i z a k * raiseOne Q w k z) =
    raiseOne Q (oneD Γ i w) a z := by
  have H : smoothEnd (col w) := by
    intro b c
    by_cases h : c=none <;> simp only [col,h,if_true,if_false] <;> first | exact hw b | exact contDiff_const
  have E : md i (col w) - trans (Γ i) * col w = col (oneD Γ i w) := by
    funext y b c
    by_cases h : c=none
    · simp [col,md,Subsidiary.trans,oneD,h,Matrix.mul_apply]
    · simp [col,md,Subsidiary.trans,h,Matrix.mul_apply,coordD_fderiv i (differentiable_const (0:ℝ))]
  have P : md i (Q * col w) + Γ i * (Q * col w) = Q * col (oneD Γ i w) := by
    rw [md_mul hq H,hc i,← E]
    noncomm_ring
  rw [col_raise,col_raise] at P
  have D := congrArg (fun X : EndField => X z a none) P
  simp only [Pi.add_apply,Pi.mul_apply,Matrix.add_apply,Matrix.mul_apply,md,col,if_true] at D
  exact D

theorem divergence_one_density {Γ : Index → EndField} {Q : EndField}
    (hq : smoothEnd Q) (hc : ParallelInverse Γ Q)
    {V : Field} (hv : Differentiable ℝ V) (tr : VolumeTrace Γ V)
    {w : OneForm} (hw : ∀ a, ContDiff ℝ ∞ (w a)) (z : SpaceTime) :
    (∑ a, coordD a (fun y => V y * raiseOne Q w a y) z) = V z * divOne Γ Q w z := by
  have R (a) : ContDiff ℝ ∞ (raiseOne Q w a) :=
    ContDiff.sum fun k _ => (hq a k).mul (hw k)
  have S : (∑ a, (∑ k, Γ k z k a) * raiseOne Q w a z) =
      ∑ a, ∑ k, Γ a z a k * raiseOne Q w k z := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
  simp only [divOne,← raised_derivative hq hc hw,fun a => coordD_product hv ((R a).differentiable (by simp)) a z,fun a => tr a z,Finset.sum_add_distrib]
  simp only [mul_assoc,← Finset.mul_sum,S]
  ring

def conn (f : Fields) := leviCivita (metric f) (co f)

theorem volume_trace (hf : RegularFields f) : VolumeTrace (conn f) (dens f) := by
  rw [← volume_eq hf]
  exact canonical_volumeTrace (metric_smooth hf) (metric_symm f) (metric_co hf) (metric_det_neg hf)

theorem covariant_one (hf : RegularFields f) {w : OneForm} (hw : ∀ a, ContDiff ℝ ∞ (w a))
    (z : SpaceTime) :
    (∑ a, coordD a (fun y => dens f y * raiseOne (co f) w a y) z) =
    dens f z * divOne (conn f) (co f) w z :=
  divergence_one_density (co_smooth hf)
    (leviCivita_inverse_parallel (metric_smooth hf) (co_smooth hf) (metric_symm f) (metric_co hf))
    ((dens_smooth hf).differentiable (by simp)) (volume_trace hf) hw z

theorem covariant_two (hf : RegularFields f) (b : Index) (z : SpaceTime) :
    (∑ a, coordD a (fun y => dens f y * raiseFaraday (co f) (faraday (potential f)) y a b) z) =
    dens f z * maxwellSource (conn f) (co f) (faraday (potential f)) b z := by
  have S : trans (raiseFaraday (co f) (faraday (potential f))) =
      -raiseFaraday (co f) (faraday (potential f)) := by
    simp only [raiseFaraday,trans_mul,co_symm hf,faraday_skew,mul_neg,neg_mul,mul_assoc]
  have F : smoothEnd (faraday (potential f)) := smooth_faraday (temporalPotential_smooth hf.A)
  exact divergence_twoForm_density (leviCivita_torsionFree (metric_symm f) (co f))
    ((dens_smooth hf).differentiable (by simp)) (volume_trace hf)
    (((co_smooth hf).mul F).mul (co_smooth hf)) S b z

#print axioms covariant_one
#print axioms covariant_two
end EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
