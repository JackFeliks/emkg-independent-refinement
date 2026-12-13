import ChargedODEComponents
import GowdyFieldJets

/-! The canonical velocity is calculated from the evolving metric and both
matter sectors, including the gravitational reaction to the electric field. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged
open Physical Gowdy
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

def phaseRate (κ e μ : ℝ) (s : State) : CanonicalPoint :=
  let tx := 2*v s*w s/(κ*m s^2) - (E s^2 + μ^2*R s^2*f s^2)/2
  let ty := w s*(v s+w s/2)/(κ*R s) - R s*(e^2*a s^2+μ^2*m s^2)*f s^2/2
  ((diagPack (2*v s*m s^2) (w s*R s) (w s*R s) (m s*R s*(v s+w s)),diagPack tx ty ty 0),
    (along (m s^2*E s),(p s,0)),
    (along (-(e^2*R s^2*a s*f s^2)),(-(R s^2*(e^2*a s^2+μ^2*m s^2)*f s),0)))

private theorem along_deriv {z : ℝ → ℝ} {d t : ℝ} (h : HasDerivAt z d t) :
    HasDerivAt (fun r => along (z r)) (along d) t := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i <;> first | exact h | exact hasDerivAt_const _ _

theorem Sol.phase_rate {κ e μ t : ℝ} {c : ℝ → State} (h : Sol κ e μ c t) (hk : κ ≠ 0) :
    HasDerivAt (fun r => phase κ (c r)) (phaseRate κ e μ (c t)) t := by
  have hm := (m_pos (c t)).ne'
  have hr := (R_pos (c t)).ne'
  have X := diagPack_deriv (h.dm.pow 2) h.dR h.dR (h.dm.fun_mul h.dR)
  have tx := h.dw.neg.div ((h.dm.pow 2).const_mul κ) (mul_ne_zero hk (pow_ne_zero _ hm))
  have ty := (h.dv.fun_add (h.dw.div_const 2)).neg.div (h.dR.const_mul κ) (mul_ne_zero hk hr)
  have M := diagPack_deriv tx ty ty (hasDerivAt_const t (0:ℝ))
  have Y := ((along_deriv h.da).prodMk (h.df.prodMk (hasDerivAt_const t (0:ℝ)))).prodMk
    ((along_deriv h.dE).prodMk (h.dp.prodMk (hasDerivAt_const t (0:ℝ))))
  apply ((X.prodMk M).prodMk Y).congr_deriv
  simp only [phaseRate,electric,mass,interaction,Pi.pow_apply,Pi.neg_apply]
  congr 3 <;> field_simp <;> ring

end EMKG.Full.Geometry.Charged
