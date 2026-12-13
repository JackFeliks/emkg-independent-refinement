import TimeJetFormal

/-! Prolong the canonical evolution by the gradient slots used in the
Hamiltonian density. The packing and projection are both linear. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Physical
open scoped ContDiff
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 180000

abbrev Prolonged := CanonicalPoint × OJet

def prolong (f : Fields) (z : SpaceTime) : Prolonged := (fieldValue f z,fieldJet f z)

def conf (p : CanonicalPoint) := (p.1.1,p.2.1.1,p.2.1.2)

def packExtended (p : CanonicalPoint × (Axis → (Physical.V × (Axis → ℝ) × Repair.Midpoint.Plane))) :
    Prolonged :=
  (p.1,(p.1.1.1,p.1.1.2,fun i => (p.2 i).1,0),(p.1.2.1.2,p.1.2.2.2),
    (p.1.2.1.1,p.1.2.2.1),(0,fun i => (p.2 i).2.2),
    fun i j => (p.2 i).2.1 j - (p.2 j).2.1 i)

private def confLinear : CanonicalPoint →L[ℝ] (Physical.V × (Axis → ℝ) × Repair.Midpoint.Plane) :=
  bounded {toFun := conf, map_add' := by intros; rfl, map_smul' := by intros; rfl}

private def packLinear :
    (CanonicalPoint × (Axis → (Physical.V × (Axis → ℝ) × Repair.Midpoint.Plane))) →L[ℝ] Prolonged :=
  bounded {
    toFun := packExtended
    map_add' := by
      intro p q
      simp only [packExtended,Prod.fst_add,Prod.snd_add,Prod.mk_add_mk,Pi.add_apply,add_zero,
        ← sub_add_sub_comm]
      rfl
    map_smul' := by
      intro a p
      simp only [packExtended,Prod.smul_fst,Prod.smul_snd,Prod.smul_mk,Pi.smul_apply,smul_zero,
        RingHom.id_apply,← smul_sub]
      rfl }

theorem packExtended_analytic : ContDiff ℝ ω packExtended := packLinear.contDiff

theorem conf_analytic : ContDiff ℝ ω conf := confLinear.contDiff

private theorem commutes {U W : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (L : U →L[ℝ] W)
    {u : SpaceTime → U} (hu : ContDiff ℝ ∞ u) (z v : SpaceTime) :
    fderiv ℝ (fun w => L (u w)) z v = L (fderiv ℝ u z v) :=
  congrArg (fun D : SpaceTime →L[ℝ] W => D v)
    (L.hasFDerivAt.comp z (hu.differentiable (by simp) z).hasFDerivAt).fderiv

theorem prolong_eq {f : Fields} (hf : RegularFields f) :
    prolong f = fun z => packExtended (fieldValue f z,spatialD (fun w => conf (fieldValue f w)) z) := by
  funext z
  have E : spatialD (fun w => conf (fieldValue f w)) z =
      fun i => conf (spatialD (fieldValue f) z i) :=
    funext fun i => commutes confLinear (field_smooth hf) z (direction i)
  unfold prolong
  rw [E,← packed hf]
  rfl

theorem dt_prolong {f : Fields} (hf : RegularFields f) :
    dt (prolong f) = fun z => packExtended
      (dt (fieldValue f) z,spatialD (fun w => conf (dt (fieldValue f) w)) z) := by
  have h := field_smooth hf
  let c := fun w => conf (fieldValue f w)
  have hc : ContDiff ℝ ∞ c := confLinear.contDiff.comp h
  have dc : dt c = fun w => conf (dt (fieldValue f) w) :=
    funext fun z => commutes confLinear h z timeAxis
  have G : dt (spatialD c) = spatialD (dt c) := by
    rw [dt_pi (smooth_spatial hc)]
    exact funext fun z => funext fun i => congrFun (dt_dx hc i) z
  rw [prolong_eq hf]
  funext z
  have P := (h.differentiable (by simp) z).hasFDerivAt.prodMk
    ((smooth_spatial hc).differentiable (by simp) z).hasFDerivAt
  have E : dt (fun y => (fieldValue f y, spatialD c y)) z =
      (dt (fieldValue f) z,dt (spatialD c) z) :=
    congrArg (fun D : SpaceTime →L[ℝ] CanonicalPoint × _ => D timeAxis) P.fderiv
  refine (commutes packLinear (h.prodMk (smooth_spatial hc)) z timeAxis).trans ?_
  rw [G,dc] at E
  exact congrArg packExtended E

#print axioms dt_prolong
end EMKG.Full.Geometry.Charged.Jets
