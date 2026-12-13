import RawSmoothOperator

/-! Reconstruction of the full affine operator from its rank-one
symbol at the three coordinate covectors. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Hyper
open Physical Finset Repair.Midpoint Repair.Midpoint.Gauge
open Set
open scoped Matrix ContDiff RealInnerProductSpace Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576
variable {κ e μ T : ℝ} {f : Fields}


private theorem backG_add (κ : ℝ) (X : V) (u v : Grav) :
    backG κ X (u + v) = backG κ X u + backG κ X v := by
  refine Prod.ext ?_ rfl
  simp only [backG,recover,gaugeTerm,Prod.fst_add,Prod.snd_add,Pi.add_apply,map_add,
    sum_add_distrib,← sub_add_sub_comm,smul_add]

private theorem backG_smul (κ : ℝ) (X : V) (r : ℝ) (u : Grav) :
    backG κ X (r • u) = r • backG κ X u := by
  refine Prod.ext ?_ rfl
  simp only [backG,recover,gaugeTerm,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,map_smul,
    ← smul_sum,← smul_sub]
  rw [smul_comm]

private theorem gDiff_add (X : V) (u v : Axis → Grav) :
    gDiff X (fun i => u i + v i) = gDiff X u + gDiff X v := by
  refine Prod.ext ?_ (funext fun i => ?_)
  all_goals
    simp only [gDiff,Prod.fst_add,Prod.snd_add,Pi.add_apply,smul_add,sum_add_distrib]
    abel

private theorem gDiff_smul (X : V) (r : ℝ) (u : Axis → Grav) :
    gDiff X (fun i => r • u i) = r • gDiff X u := by
  refine Prod.ext ?_ (funext fun i => ?_)
  all_goals
    simp only [gDiff,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_add,smul_sum,
      smul_comm r]

private theorem mRate_smul (r : ℝ) (u : Axis → Matter) :
    mRate (fun i => r • u i) = r • mRate u := by
  refine Prod.ext ?_ (Prod.ext (funext fun i => ?_)
    (Prod.ext (funext fun i => ?_) (funext fun i => funext fun j => ?_)))
  all_goals
    simp only [mRate,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_sum,smul_sub]

def rawLinear (κ : ℝ) (X : V) : (Axis → State) →ₗ[ℝ] State where
  toFun := rawOperator κ X
  map_add' u v := by
    have H (a b : Grav) : liftG κ X (a+b) = liftG κ X a + liftG κ X b :=
      congrArg Prod.fst (lift_add κ X (a,0) (b,0))
    simp only [rawOperator,Pi.add_apply,Prod.fst_add,Prod.snd_add,H,mAction_add,smul_add,
      sum_add_distrib,gDiff_add,backG_add,mRate_add,Prod.mk_add_mk,add_zero]
  map_smul' r u := by
    have H (a : Grav) : liftG κ X (r • a) = r • liftG κ X a :=
      congrArg Prod.fst (lift_smul κ X r (a,0))
    simp only [rawOperator,Pi.smul_apply,Prod.smul_fst,Prod.smul_snd,H,mAction_smul,
      gDiff_smul,backG_smul,mRate_smul,Prod.smul_mk,smul_zero,RingHom.id_apply,
      smul_sum,smul_comm r]

def symbolLinear (κ : ℝ) (X : V) (ξ : Spatial) : State →ₗ[ℝ] State where
  toFun := projectedMatrix κ X ξ
  map_add' u v := by
    have E (w : State) : projectedMatrix κ X ξ w =
        rawLinear κ X (fun i => ξ i • projectState w) := (raw_rank κ X ξ (projectState w)).symm
    rw [E,E,E,← map_add]
    simp only [map_add,smul_add,Pi.add_def]
  map_smul' r u := by
    have E (w : State) : projectedMatrix κ X ξ w =
        rawLinear κ X (fun i => ξ i • projectState w) := (raw_rank κ X ξ (projectState w)).symm
    rw [E,E,RingHom.id_apply,← map_smul]
    simp only [map_smul,Pi.smul_def,smul_comm r]

theorem projected_split (κ e μ : ℝ) (s : State) (D : Axis → State) :
    projectedRHS κ e μ s D = rawSource κ e μ s +
      ∑ i, projectedMatrix κ s.1.1 (Pi.single i 1) (D i) := by
  have E : (fun i => projectState (D i)) =
      ∑ i, (fun j => ((Pi.single i 1 : Spatial) j) • projectState (D i)) := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply,ite_smul]
  change rawSource κ e μ s + rawLinear κ s.1.1 (fun i => projectState (D i)) = _
  rw [E,map_sum]
  exact congrArg (rawSource κ e μ s + ·) (sum_congr rfl fun i _ =>
    raw_rank κ s.1.1 (Pi.single i 1) (projectState (D i)))

#print axioms projected_split
#print axioms symbolLinear
end EMKG.Full.Geometry.Charged.Jets.Hyper
