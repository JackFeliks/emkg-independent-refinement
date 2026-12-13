import MatterShear

noncomputable section
namespace EMKG.Full.MatterSymbol
open Physical Relative Repair.Midpoint Repair.Midpoint.Gauge
open scoped ContDiff
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

def regular (j : OJet) : Prop := 0 < (q j.1.1).det ∧ 0 < N j.1.1

theorem smooth_density (κ e μ : ℝ) (j : OJet) (hj : regular j) :
    ContDiffAt ℝ ∞ (continuumDensity κ e μ) j := by
  rw [density_zero]
  exact (oDensity_smooth κ e μ 0 (identify j) hj.1 hj.2).comp _
    identify.contDiff.contDiffAt

def fastForm (e μ : ℝ) (j : OJet) (x y : Fast) :=
  hess (mat e μ) (liftJet j) (embed x) (embed y)

theorem fast_restriction (κ e μ : ℝ) (j : OJet) (hj : regular j)
    (x : Input) (y : Fast) :
    hess (continuumDensity κ e μ) j (raw x) (fast y) =
      fastForm e μ j (shear e j.2.1.1 x) y := by
  refine mixed (continuumDensity κ e μ) (mat e μ) j (raw x) (fast y) (liftJet j)
    (embed (shear e j.2.1.1 x)) (embed y) (constantPart κ j) ?_ ?_ (frozen_density κ e μ j x y)
  · intro t
    refine (smooth_density κ e μ (j + t • raw x) ?_).of_le (WithTop.coe_le_coe.mpr (le_top (a := (3 : ENat))))
    simpa only [regular, raw, Prod.fst_add,Prod.smul_fst,Prod.fst_zero,smul_zero,add_zero] using hj
  · intro t
    apply mat_smooth
    simpa only [Domain, embed, liftJet, fast, raw, Prod.snd_add, Prod.fst_add,
      Prod.smul_snd, Prod.smul_fst, Prod.fst_zero,smul_zero, add_zero, regular] using hj

theorem fast_symm (e μ : ℝ) (j : OJet) (hj : regular j) (x y : Fast) :
    fastForm e μ j x y = fastForm e μ j y x :=
  ((mat_smooth e μ (liftJet j) hj).isSymmSndFDerivAt (by norm_num [minSmoothness])).eq _ _

theorem fast_positive (e μ : ℝ) (j : OJet) (hq : (q j.1.1).PosDef) (hn : 0 < N j.1.1)
    (ht : Timelike j.1.1) {x : Fast} (hx : x ≠ 0) : 0 < fastForm e μ j x x := by
  have he : embed x ≠ 0 := by
    intro h
    apply hx
    refine Prod.ext (congrArg (fun z : Jet => z.2.2.1.2) h)
      (Prod.ext (congrArg (fun z : Jet => z.2.2.2.1.2.1.2) h)
        (Prod.ext (congrArg (fun z : Jet => z.2.2.2.1.1.2) h) ?_))
    funext i
    fin_cases i
    · exact congrArg (fun z : Jet => z.2.2.2.1.2.2 1 2) h
    · exact congrArg (fun z : Jet => z.2.2.2.1.2.2 2 0) h
    · exact congrArg (fun z : Jet => z.2.2.2.1.2.2 0 1) h
  unfold fastForm
  rw [mat_hess e μ (liftJet j) (embed x) ⟨hq.det_pos, hn⟩ rfl (high x)]
  exact mul_pos (by norm_num) (principal_skew e μ (liftJet j) (embed x) hq hn ht (high x) (skew x) he)

#print axioms smooth_density
#print axioms fast_restriction
#print axioms fast_symm
#print axioms fast_positive
end EMKG.Full.MatterSymbol

