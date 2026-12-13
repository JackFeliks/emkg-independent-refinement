import HyperGradient

/-! Pull back the canonical equations to the independent variables.
The projection in the reverse implication recovers all six fields. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Hyper
open Physical Finset Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {κ e μ : ℝ} {X : V}


variable {f : Fields}

def read : State →L[ℝ] CanonicalPoint :=
  bounded {
    toFun := fun s => ((s.1.1,s.2.1.1),(s.1.2.2,s.1.2.1),(s.2.2.2.2.1,s.2.2.1))
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

def readJet : OJet →L[ℝ] CanonicalPoint :=
  bounded {
    toFun := fun j => ((j.1.1,j.1.2.1),(j.2.2.1.1,j.2.1.1),(j.2.2.1.2,j.2.1.2))
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

theorem read_vars (e : ℝ) (hf : RegularFields f) (z : SpaceTime) :
    read (dt (vars e f) z) = timeField f z := by
  have P := (read.hasFDerivAt.comp z ((vars_smooth e hf).differentiable (by simp) z).hasFDerivAt)
  have E := congrArg (fun L : SpaceTime →L[ℝ] CanonicalPoint => L timeAxis) P.fderiv.symm
  exact E.trans (congrFun (dt_field hf) z)

theorem read_push (e : ℝ) (j k : OJet) :
    read (fderiv ℝ (observe e) j k) = readJet k := by
  have U := (observe_smooth e).differentiable (by simp) j
  have A := read.hasFDerivAt.comp j U.hasFDerivAt
  have H : read ∘ observe e = readJet := rfl
  rw [H] at A
  exact congrArg (fun L : OJet →L[ℝ] CanonicalPoint => L k) (A.unique readJet.hasFDerivAt)

theorem high_push (e : ℝ) (l : Base) (u d : Fast) :
    fderiv ℝ (observe e) (embed e l u) (put d) = ((0,d) : State) := by
  have H := ((observe_smooth e).differentiable (by simp) (embed e l u)).hasFDerivAt
  have L : HasDerivAt (fun t : ℝ => embed e l (u + t • d)) (put d) 0 := by
    simp only [embed_line]
    simpa using! (((hasDerivAt_id' (0:ℝ)).smul_const (put d)).const_add (embed e l u))
  have D := H.comp_hasDerivAt_of_eq 0 L (by simp)
  apply D.unique
  simp only [Function.comp_def,observe_embed]
  exact (hasDerivAt_const _ _).prodMk (by
    simpa using! (((hasDerivAt_id' (0:ℝ)).smul_const d).const_add u))

def push (e : ℝ) (j g : OJet) (F : Axis → OJet) :=
  fderiv ℝ (observe e) j (prolongAssemble (g,F)).2

theorem rate_split (g : OJet) (F : Axis → OJet) :
    (prolongAssemble (g,F)).2 = (prolongAssemble (g,0)).2 +
      put (spatial (fun i => takeFast (F i))) := by
  simp only [prolongAssemble,packExtended,assemble,configFlux,put,spatial,takeFast,takeG,takeM,
    gRate,mRate,Pi.zero_apply,Prod.fst_zero,Prod.snd_zero,sub_zero,
    Finset.sum_const_zero,neg_sub,Prod.mk_add_mk,Pi.add_def,add_zero,zero_add]
  simp only [sub_eq_neg_add]

theorem push_split (e : ℝ) (l : Base) (u : Fast) (g : OJet) (F : Axis → OJet) :
    push e (embed e l u) g F =
    push e (embed e l u) g 0 + (0, spatial (fun i => takeFast (F i))) := by
  unfold push
  rw [rate_split g F,map_add,high_push]

theorem vars_iff (κ e μ T : ℝ) (hf : RegularFields f) (hp : PeriodicFields f) :
    VariationalLaw κ e μ T f ↔ ∀ t ∈ Set.Icc 0 T, ∀ x : Spatial,
      dt (vars e f) (t,x) = push e (fieldJet f (t,x)) (continuumFlux κ e μ f (t,x))
        (spatialD (continuumFlux κ e μ f) (t,x)) := by
  constructor
  · intro H t ht x
    have D := (prolong_exact κ e μ T hf hp).mp H t ht x
    rw [prolongRHS,prolongInput_eq hf,fluxData_eq κ e μ hf] at D
    let z := (t,x)
    have U := ((jet_smooth hf).differentiable (by simp) z).hasFDerivAt
    have L := ((prolong_smooth hf).differentiable (by simp) z).hasFDerivAt.snd
    have E : dt (fieldJet f) z = (dt (prolong f) z).2 :=
      congrArg (fun A : SpaceTime →L[ℝ] OJet => A timeAxis) L.fderiv
    have R : dt (vars e f) z = fderiv ℝ (observe e) (fieldJet f z) (dt (fieldJet f) z) :=
      congrArg (fun A : SpaceTime →L[ℝ] State => A timeAxis)
        ((((observe_smooth e).differentiable (by simp) (fieldJet f z)).hasFDerivAt.comp z U).fderiv)
    exact R.trans (congrArg (fderiv ℝ (observe e) (fieldJet f z))
      (E.trans (congrArg Prod.snd D)))
  · intro H
    apply (variational_iff κ e μ f hf hp T).mpr
    intro t ht x
    have K := congrArg read (H t ht x)
    rw [read_vars e hf,push,read_push] at K
    exact K

#print axioms vars_iff
end EMKG.Full.Geometry.Charged.Jets.Hyper
