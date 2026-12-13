import ChargedHamiltonVelocity
import ChargedHamiltonNormal

/-! The exact directional derivative of the complete continuum Hamiltonian
on an evolving electric and charged scalar background. No restriction is
placed on the dependence of the smooth periodic test fields on space. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged
open Physical Set Gowdy Hamilton Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

theorem hamilton_split (κ e μ : ℝ) (z : CanonicalPoint) :
    homogeneousH κ e μ z = normal κ e μ z + drive κ e z := by
  rw [homogeneousH_polynomial]
  unfold gaugePolynomial normal drive primary
  ring

theorem phase_variation (κ e μ : ℝ) (s : State) (hk : κ ≠ 0) (h0 : constraint κ e μ s = 0)
    (U : CanonicalPoint) :
    HasDerivAt (fun r : ℝ => homogeneousH κ e μ (phase κ s + r • U)) (pointOmega (phaseRate κ e μ s) U) 0 := by
  have hn := normal_deriv κ (m s) (R s) (v s) (w s) (a s) (E s) (f s) (p s) e μ U hk
    (m_pos s) (R_pos s) h0
  have hd := drive_deriv κ (m s) (R s) (v s) (w s) (a s) (E s) (f s) (p s) e U hk
    (m_pos s) (R_pos s)
  simp only [hamilton_split]
  apply (hn.fun_add hd).congr_deriv
  simp [normalWork,pointOmega,phaseRate,diagPack_inner,along,Fin.sum_univ_three,dot]
  ring

theorem hamilton_law {κ e μ T : ℝ} {c : ℝ → State} (hk : κ ≠ 0)
    (hs : ContDiff ℝ ∞ (fun t => phase κ (c t))) (h : ∀ t ∈ Icc 0 T, Sol κ e μ c t)
    (h0 : ∀ t ∈ Icc 0 T, constraint κ e μ (c t) = 0) :
    VariationalLaw κ e μ T (homogeneous (fun t => phase κ (c t))) := by
  refine homogeneous_law κ e μ T _ hs (fun t => (metric_positive _ _ (m_pos (c t)) (R_pos (c t))).det_pos)
    (fun t => mul_pos (m_pos (c t)) (R_pos (c t))) ?_
  intro t ht U
  rw [((h t ht).phase_rate hk).deriv]
  exact phase_variation κ e μ (c t) hk (h0 t ht) U

#print axioms phase_variation
#print axioms hamilton_law
end EMKG.Full.Geometry.Charged
