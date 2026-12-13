import ConstraintClosure

/-! Differentiation with respect to a smooth parameter on the compact
spatial cell. The profile only needs to be smooth near parameter zero. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

theorem spatialIntegral_rate_at {F : ℝ → SpaceTime → ℝ} {D : SpaceTime → ℝ}
    (h : ∀ z, ContDiffAt ℝ 1 (fun w : ℝ × SpaceTime => F w.1 w.2) (0,z))
    (H : ∀ z, HasDerivAt (fun r => F r z) (D z) 0) (t : ℝ) :
    HasDerivAt (fun r => spatialIntegral (F r) t) (spatialIntegral D t) 0 := by
  let G (w : ℝ × SpaceTime) := F w.1 w.2
  let a (x : Spatial) : ℝ × SpaceTime := (0,t,x)
  let b (_ : Spatial) : ℝ × SpaceTime := (1,0)
  have L (x : Spatial) (r : ℝ) : G (a x + r • b x) = F r (t,x) := by
    simp [G,a,b]
  have C (x : Spatial) : fderiv ℝ G (a x) (b x) = D (t,x) := by
    have R := homogeneous_line_change G (a x) (b x)
      ((h (t,x)).differentiableAt one_ne_zero)
    simp only [L] at R
    exact R.unique (H (t,x))
  have J := integral_line_deriv G a b
    (continuous_const.prodMk (continuous_const.prodMk continuous_id)) continuous_const
    (fun x _ => h (t,x))
  simpa only [spatialIntegral,L,C] using J

theorem spatialIntegral_rate {F : ℝ → SpaceTime → ℝ} {D : SpaceTime → ℝ}
    (h : ContDiff ℝ ∞ (fun w : ℝ × SpaceTime => F w.1 w.2))
    (H : ∀ z, HasDerivAt (fun r => F r z) (D z) 0) (t : ℝ) :
    HasDerivAt (fun r => spatialIntegral (F r) t) (spatialIntegral D t) 0 :=
  spatialIntegral_rate_at (fun _ => h.contDiffAt.of_le (by simp)) H t

#print axioms spatialIntegral_rate
end EMKG.Full.Geometry.Charged.Jets.ADM
