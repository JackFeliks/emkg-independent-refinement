import RateScalarVariationParts

/-! Integrated first variation of the smeared normal matter Hamiltonian
in both real scalar components and both scalar momenta. Spatial
periodicity of the momentum direction is not needed. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

theorem spatialIntegral_parts_rate {F : ℝ → SpaceTime → ℝ} {D P : SpaceTime → ℝ}
    {B : Axis → SpaceTime → ℝ}
    (h : ContDiff ℝ ∞ (fun w : ℝ × SpaceTime => F w.1 w.2))
    (H : ∀ z, HasDerivAt (fun r => F r z) (D z) 0)
    (parts : ∀ z, D z = P z + ∑ i, spatialD (B i) z i)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (pB : ∀ i, FieldPeriodic (B i)) (t : ℝ) :
    HasDerivAt (fun r => spatialIntegral (F r) t) (spatialIntegral P t) 0 := by
  let G (w : ℝ × SpaceTime) := F w.1 w.2
  have E (z) : fderiv ℝ G (0,z) (1,0) = D z := by
    have R := homogeneous_line_change G (0,z) (1,0) (h.differentiable (by simp) _)
    have L (r : ℝ) : G ((0,z)+r • ((1,0) : ℝ × SpaceTime)) = F r z := by simp [G]
    simp only [L] at R
    exact R.unique (H z)
  have DC : Continuous D := by
    rw [← funext E]
    exact ((contDiff_infty_iff_fderiv.mp h).2.continuous.comp
      (continuous_const.prodMk continuous_id)).clm_apply continuous_const
  have PC : Continuous P := by
    have J : P = fun z => D z - ∑ i, spatialD (B i) z i := by
      funext z
      rw [parts,add_sub_cancel_right]
    rw [J]
    exact DC.sub (continuous_finsetSum _ fun i _ => (smooth_dx (hB i) i).continuous)
  apply (spatialIntegral_rate h H t).congr_deriv
  rw [funext parts]
  exact spatialIntegral_add_divergence PC B hB pB t

theorem normal_scalar_variation (e μ : ℝ) {f : Fields} (hf : RegularFields f)
    (hp : PeriodicFields f) {s : Scalar} (S : Test s) {u w : SpaceTime → Plane}
    (hu : ContDiff ℝ ∞ u) (pu : FieldPeriodic u) (hw : ContDiff ℝ ∞ w) (t : ℝ) :
    HasDerivAt (fun r => spatialIntegral (fun z =>
      s z * (vol (f.X z) * normalMatterEnergy e μ (scalarCurve f u w r) z)) t)
      (spatialIntegral (fun z =>
        dot (s z • normalScalarEuler e μ f z - vol (f.X z) • normalPhiTerm e f z (spatialD s z)) (u z) +
        dot ((s z / vol (f.X z)) • f.p z) (w z)) t) 0 :=
  spatialIntegral_parts_rate (F:=scalarAction e μ f s u w) (D:=scalarWork e μ f s u w)
    (P:=scalarPair e μ f s u w) (B:=scalarBoundary e f s u)
    (scalar_action_smooth e μ hf S.left hu hw) (scalar_action_rate e μ hf s hu w)
    (scalar_point_parts e μ hf S.left hu w)
    (scalarBoundary_smooth e hf S.left hu)
    (scalarBoundary_periodic e hf hp (S.periodic trivial) pu) t

#print axioms spatialIntegral_parts_rate
#print axioms normal_scalar_variation
end EMKG.Full.Geometry.Charged.Jets.ADM
