import LongitudinalAlgebra

/-! Fréchet derivatives of the actual fields in the torus spacetime chart
reproduce the full canonical pairing for the inverse wave construction. -/
noncomputable section
namespace EMKG.Full.Geometry.Longitudinal
open Physical Matrix
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 1500000

theorem config_deriv {s b : ℝ → ℝ} {a ds db : ℝ} (hs : HasDerivAt s ds a) (hb : HasDerivAt b db a) :
    HasDerivAt (fun r => config (s r) (b r)) (tangent (s a) ds db) a := by
  have E : HasDerivAt (fun r => (s r)^2) (2*s a*ds) a := by
    change HasDerivAt (s^2) _ a
    simpa using hs.pow 2
  have M : HasDerivAt (fun r => metric (s r)) (metricTangent (s a) ds) a := by
    apply hasDerivAt_pi.mpr; intro i; apply hasDerivAt_pi.mpr; intro j
    fin_cases i <;> fin_cases j <;> first | exact hasDerivAt_const _ _ | exact E
  have B : HasDerivAt (fun r => beta (b r)) (beta db) a := by
    apply hasDerivAt_pi.mpr; intro i
    fin_cases i <;> first | exact hb | exact hasDerivAt_const _ _
  exact packInitial.hasFDerivAt.comp_hasDerivAt a (M.prodMk ((hasDerivAt_const a (1:ℝ)).prodMk B))

private def pr : SpaceTime →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ Spatial).prod
    ((ContinuousLinearMap.proj 0 : Spatial →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ ℝ Spatial))

theorem timeProjection {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] {f : ℝ × ℝ → B}
    (hf : Differentiable ℝ f) (z : SpaceTime) :
    fderiv ℝ (fun w => f (project w)) z timeAxis = deriv (fun t => f (t,z.2 0)) z.1 := by
  have E := ((hf (pr z)).hasFDerivAt.comp z pr.hasFDerivAt).fderiv
  have F := (hf (project z)).hasFDerivAt.comp_hasDerivAt z.1
    ((hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 (z.2 0)))
  exact (congrArg (fun L : SpaceTime →L[ℝ] B => L timeAxis) E).trans F.deriv.symm

theorem spaceProjection {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] {f : ℝ × ℝ → B}
    (hf : Differentiable ℝ f) (z : SpaceTime) (i : Axis) :
    spatialD (fun w => f (project w)) z i = if i=0 then deriv (fun s => f (z.1,s)) (z.2 0) else 0 := by
  have E := ((hf (pr z)).hasFDerivAt.comp z pr.hasFDerivAt).fderiv
  have F := (hf (project z)).hasFDerivAt.comp_hasDerivAt (z.2 0)
    ((hasDerivAt_const (z.2 0) z.1).prodMk (hasDerivAt_id' (z.2 0)))
  change (fderiv ℝ (f ∘ pr) z) (direction i) = _
  rw [E]
  change fderiv ℝ f (project z) (0,(Pi.single i (1:ℝ) : Spatial) 0) = _
  by_cases h : i=0
  · subst i; simp only [Pi.single_eq_same,if_true]; exact F.deriv.symm
  · simp [h]
    exact map_zero _

namespace Seed
variable (d : Seed)
def lengthX (z : SpaceTime) := deriv (fun s => d.m (z.1,s)) (z.2 0)
def driftX (z : SpaceTime) := deriv (fun s => d.b (z.1,s)) (z.2 0)

private theorem pairConfig_smooth : ContDiff ℝ ∞ (fun w => config (d.m w) (d.b w)) := by
  apply packInitial.contDiff.comp
  apply ContDiff.prodMk _ (contDiff_const.prodMk _)
  · apply contDiff_pi.mpr; intro i; apply contDiff_pi.mpr; intro j
    simp only [metric,Matrix.diagonal_apply]
    split_ifs <;> first | exact contDiff_const | exact d.m_smooth.pow 2
  · apply contDiff_pi.mpr; intro i
    unfold beta; split_ifs <;> first | exact contDiff_const | exact d.b_smooth

theorem spatial_jet (z : SpaceTime) :
    spatialD d.X z = spatialJet (d.length z) (d.lengthX z) (d.driftX z) := by
  funext i
  have H := spaceProjection (d.pairConfig_smooth.differentiable (by simp)) z i
  change spatialD d.X z i = if i=0 then deriv (fun s => config (d.m (z.1,s)) (d.b (z.1,s))) (z.2 0) else 0 at H
  rw [H]
  have dm : DifferentiableAt ℝ (fun s => d.m (z.1,s)) (z.2 0) :=
    (d.m_smooth.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _
  have db : DifferentiableAt ℝ (fun s => d.b (z.1,s)) (z.2 0) :=
    (d.b_smooth.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _
  rw [(config_deriv dm.hasDerivAt db.hasDerivAt).deriv]
  rfl

theorem time_jet (z : SpaceTime) :
    fderiv ℝ d.X z timeAxis = tangent (d.length z)
      (d.drift z*d.lengthX z+d.length z*d.driftX z) (d.drift z*d.driftX z+d.lengthX z/(d.length z)^3) := by
  have H := timeProjection (d.pairConfig_smooth.differentiable (by simp)) z
  change fderiv ℝ d.X z timeAxis = deriv (fun t => config (d.m (t,z.2 0)) (d.b (t,z.2 0))) z.1 at H
  rw [H]
  have dm : DifferentiableAt ℝ (fun t => d.m (t,z.2 0)) z.1 :=
    (d.m_smooth.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) _
  have db : DifferentiableAt ℝ (fun t => d.b (t,z.2 0)) z.1 :=
    (d.b_smooth.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) _
  rw [(config_deriv dm.hasDerivAt db.hasDerivAt).deriv,d.metric_evolution,d.shift_evolution]
  rfl

theorem canonical_work (z : SpaceTime) (W : V) :
    ⟪fderiv ℝ d.X z timeAxis,W⟫ = vacuumWork (d.X z) (spatialD d.X z) W := by
  rw [d.spatial_jet,d.time_jet]
  exact longitudinal_work _ _ _ _ (d.m_pos _ _) W

theorem gauss (e : ℝ) (z : SpaceTime) : continuumGauss e d.fields z = 0 := by
  simp [continuumGauss,fields,spatialD,Repair.Midpoint.charge]

end Seed
#print axioms Seed.spatial_jet
#print axioms Seed.canonical_work
end EMKG.Full.Geometry.Longitudinal
