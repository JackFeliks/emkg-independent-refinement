import HyperGravity
import HyperMatter

/-! Exact quadratic fibre identity for the full continuum Hamiltonian
density and both high block derivatives at an arbitrary background. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Hyper
open Physical Finset Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {κ e μ : ℝ} {X : V}


def action (κ : ℝ) (X : V) (u : Fast) : Fast := (gAction κ X u.1,mAction X u.2)

theorem action_symm (κ : ℝ) (hd : 0 < (q X).det) (hn : 0 < N X) (u v : Fast) :
    fd (action κ X u) v = fd (action κ X v) u :=
  congrArg₂ (· + ·) (gAction_symm κ hd hn u.1 v.1) (mAction_symm X u.2 v.2)

theorem action_add (κ : ℝ) (X : V) (u v : Fast) :
    action κ X (u+v) = action κ X u + action κ X v :=
  Prod.ext (gAction_add κ X _ _) (mAction_add X _ _)

theorem action_smul (κ : ℝ) (X : V) (t : ℝ) (u : Fast) :
    action κ X (t • u) = t • action κ X u :=
  Prod.ext (gAction_smul κ X t _) (mAction_smul X t _)

def potential (μ : ℝ) (l : Base) :=
  N l.1 * (vol l.1 / 2 * (μ^2 * dot l.2.1 l.2.1))

theorem density_fibre (κ e μ : ℝ) {l : Base} (hd : 0 < (q l.1).det) (hn : 0 < N l.1)
    (u : Fast) : continuumDensity κ e μ (embed e l u) =
      fd (action κ l.1 u) u / 2 + potential μ l := by
  simp only [continuumDensity,embed,charged_embed,fd,action,gAction_value κ hd hn,mAction,
    md_add,rest_pair,mixed_pair,matForm,transportForm,potential]
  ring

theorem fd_right_add (u v w : Fast) : fd u (v+w) = fd u v + fd u w := by
  rw [fd_comm,fd_add,fd_comm v,fd_comm w]

theorem fd_right_smul (t : ℝ) (u v : Fast) : fd u (t • v) = t * fd u v := by
  rw [fd_comm,fd_smul,fd_comm v]

theorem density_derivative (κ e μ : ℝ) {l : Base}
    (hd : 0 < (q l.1).det) (hn : 0 < N l.1) (u d : Fast) :
    HasDerivAt (fun t : ℝ => continuumDensity κ e μ (embed e l (u + t • d)))
      (fd (action κ l.1 u) d) 0 := by
  let a := fd (action κ l.1 u) u / 2 + potential μ l
  let b := fd (action κ l.1 u) d
  let c := fd (action κ l.1 d) d / 2
  have E : (fun t : ℝ => continuumDensity κ e μ (embed e l (u + t • d))) =
      fun t => a + t*b + t^2*c := by
    funext t
    rw [density_fibre κ e μ hd hn,action_add,action_smul,fd_add,fd_smul,
      fd_right_add,fd_right_add,fd_right_smul,fd_right_smul,action_symm κ hd hn d u]
    unfold a b c
    ring
  rw [E]
  apply (((hasDerivAt_const (0:ℝ) a).fun_add ((hasDerivAt_id' 0).mul_const b)).fun_add
    (((hasDerivAt_id' 0).pow 2).mul_const c)).congr_deriv
  simp [b]

theorem flux_high (κ e μ : ℝ) {l : Base} (hd : 0 < (q l.1).det) (hn : 0 < N l.1)
    (u : Fast) :
    takeFast (jetFlux κ e μ (embed e l u)) = action κ l.1 u := by
  apply fd_ext
  intro d
  have H := ((density_at_jet (j:=embed e l u) κ e μ hd hn).differentiableAt
    (by simp)).hasFDerivAt
  have L : HasDerivAt (fun t : ℝ => embed e l (u + t • d)) (put d) 0 := by
    simp only [embed_line]
    simpa using! (((hasDerivAt_id' (0:ℝ)).smul_const (put d)).const_add (embed e l u))
  rw [← fd_odot,jetFlux,represent_pair]
  exact (H.comp_hasDerivAt_of_eq 0 L (by simp)).unique (density_derivative κ e μ hd hn u d)

def takeL : OJet →L[ℝ] Fast :=
  bounded {toFun:=takeFast, map_add' := by intros; rfl, map_smul' := by intros; rfl}

theorem flux_high_derivative (κ e μ : ℝ) {l : Base}
    (hd : 0 < (q l.1).det) (hn : 0 < N l.1) (u d : Fast) :
    takeFast (fderiv ℝ (jetFlux κ e μ) (embed e l u) (put d)) = action κ l.1 d := by
  have H := ((jetFlux_analytic (j:=embed e l u) κ e μ hd hn).differentiableAt
    (by simp)).hasFDerivAt
  have L : HasDerivAt (fun t : ℝ => embed e l (u + t • d)) (put d) 0 := by
    simp only [embed_line]
    simpa using! (((hasDerivAt_id' (0:ℝ)).smul_const (put d)).const_add (embed e l u))
  have D := takeL.hasFDerivAt.comp_hasDerivAt 0 (H.comp_hasDerivAt_of_eq 0 L (by simp))
  have E : (fun t : ℝ => takeL (jetFlux κ e μ (embed e l (u + t • d)))) =
      fun t => action κ l.1 u + t • action κ l.1 d := by
    funext t
    exact (flux_high κ e μ hd hn _).trans (by rw [action_add,action_smul])
  apply D.unique
  change HasDerivAt (fun t : ℝ => takeL (jetFlux κ e μ (embed e l (u + t • d)))) _ 0
  rw [E]
  simpa using! (((hasDerivAt_id' (0:ℝ)).smul_const (action κ l.1 d)).const_add (action κ l.1 u))

#print axioms density_fibre
#print axioms flux_high_derivative
end EMKG.Full.Geometry.Charged.Jets.Hyper
