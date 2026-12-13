import MatterCurl

noncomputable section
namespace EMKG.Full.MatterSymbol
open Physical Relative Repair.Midpoint Repair.Midpoint.Gauge
open scoped ContDiff
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

def quiet (u : OJet) : OJet := ((u.1.1,0),(u.2.1.1,0),0)
def gravityOnly (u : OJet) : OJet := ((0,u.1.2),0,0,(u.2.2.2.1.1,0),0)

private theorem separate (κ e μ : ℝ) (j u : OJet) (x : Fast) (t s : ℝ) :
    continuumDensity κ e μ (j+t • gravityOnly u+s • fast x) =
      constantPart κ (j+t • gravityOnly u) +
        (continuumDensity κ e μ (j+s • fast x) - constantPart κ j) := by
  have split (a : OJet) (r : ℝ) :
      continuumDensity κ e μ (a+r • fast x) =
        constantPart κ a + mat e μ (liftJet a+r • embed x) := by
    simpa only [zero_smul,add_zero] using frozen_density κ e μ a (0,x) x 0 r
  rw [split,split,add_sub_cancel_left]
  simp only [mat,liftJet,gravityOnly,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_zero,add_zero]

private theorem vanish (κ e μ : ℝ) (j u : OJet) (hj : regular j) (x : Fast) :
    hess (continuumDensity κ e μ) j (gravityOnly u) (fast x) = 0 := by
  let f := continuumDensity κ e μ
  have d (a : OJet) (ha : regular a) :
      HasDerivAt (fun s : ℝ => f (a+s • fast x)) (grad f a (fast x)) 0 := by
    have hh : ContDiffAt ℝ ∞ f ((fun s : ℝ => a+s • fast x) 0) := by
      simpa using smooth_density κ e μ a ha
    have line : HasDerivAt (fun s : ℝ => a+s • fast x) (fast x) 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (fast x)).const_add a
    simpa only [zero_smul,add_zero,grad,Function.comp_def] using
      (hh.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 line
  have eq : (fun t : ℝ => grad f (j+t • gravityOnly u) (fast x)) = fun _ => grad f j (fast x) := by
    funext t
    have dv := d (j+t • gravityOnly u) (by
      simpa only [regular,gravityOnly,Prod.fst_add,Prod.smul_fst,smul_zero,add_zero] using hj)
    rw [show (fun s : ℝ => f (j+t • gravityOnly u+s • fast x)) = _ from funext (separate κ e μ j u x t)] at dv
    exact dv.unique (((d j hj).sub_const _).const_add _)
  have fs : ContDiffAt ℝ 2 f j := (smooth_density κ e μ j hj).of_le
    (WithTop.coe_le_coe.mpr (le_top (a := (2 : ENat))))
  have gr : ContDiffAt ℝ 1 (grad f) j := fs.fderiv_right (by norm_num)
  have line : HasDerivAt (fun t : ℝ => j+t • gravityOnly u) (gravityOnly u) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (gravityOnly u)).const_add j
  have h : HasFDerivAt (grad f) (hess f j) ((fun t : ℝ => j+t • gravityOnly u) 0) := by
    simpa only [zero_smul,add_zero,hess] using (gr.differentiableAt one_ne_zero).hasFDerivAt
  have dd := (h.comp_hasDerivAt 0 line).clm_apply (hasDerivAt_const (0:ℝ) (fast x))
  simp only [Function.comp_apply,map_zero,add_zero] at dd
  rw [eq] at dd
  exact dd.unique (hasDerivAt_const _ _)


theorem gravity_drop (κ e μ : ℝ) (j u : OJet) (hj : regular j) (ξ : Vec) :
    incidence ξ (represent (hess (continuumDensity κ e μ) j (slow u))) =
      incidence ξ (represent (hess (continuumDensity κ e μ) j (quiet u))) := by
  let H := hess (continuumDensity κ e μ) j
  have eq : slow u = quiet u + gravityOnly u := by
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_)
      (Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_))) <;> simp [slow,quiet,gravityOnly]
  have pull (x : Fast) : H (slow u) (fast x) = H (quiet u) (fast x) := by
    rw [eq,map_add,add_apply]
    exact add_eq_left.mpr (vanish κ e μ j u hj x)
  have he : fast (incidence ξ (represent (H (slow u)))) =
      fast (incidence ξ (represent (H (quiet u)))) := by
    apply odot_ext
    intro w
    rw [odot_comm,odot_comm _ w, incidence_symmetric, incidence_symmetric ξ w,
      represent_pair,represent_pair]
    exact pull _
  have proj (v : Fast) : (project (fast v)).2 = v := by
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
    funext i
    fin_cases i <;> rfl
  have hg := congrArg (fun w : OJet => (project w).2) he
  simpa only [proj] using hg

theorem euler_reduced (κ e μ : ℝ) (f : Fields) (hf : RegularFields f) (z : SpaceTime) :
    extendedVelocity (continuumFlux κ e μ f) z = source (continuumFlux κ e μ f z) +
      (∑ i, (principal κ e μ (fieldJet f z) (axis i) (project (spatialD (fieldJet f) z i))).2) +
      ∑ i, incidence (axis i) (represent
        (hess (continuumDensity κ e μ) (fieldJet f z) (quiet (spatialD (fieldJet f) z i)))) := by
  rw [euler_slow κ e μ f hf z]
  congr 1
  exact Finset.sum_congr rfl fun i _ =>
    gravity_drop κ e μ (fieldJet f z) _ ⟨hf.det z, hf.lapse z⟩ (axis i)


def frozen (j : OJet) (i : Axis) : OJet := ((j.1.2.2.1 i,0),(j.2.2.2.1.2 i,0),0)

theorem quiet_frozen (f : Fields) (hf : RegularFields f) (z : SpaceTime) (i : Axis) :
    quiet (spatialD (fieldJet f) z i) = frozen (fieldJet f z) i := by
  let X : OJet →L[ℝ] V := bounded {
    toFun := fun u => u.1.1
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  let φ : OJet →L[ℝ] Plane := bounded {
    toFun := fun u => u.2.1.1
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have dj := ((jet_regular f hf).differentiable (by simp) z).hasFDerivAt
  have dx : spatialD f.X z i = (spatialD (fieldJet f) z i).1.1 :=
    congrArg (fun L : SpaceTime →L[ℝ] V => L (direction i)) (X.hasFDerivAt.comp z dj).fderiv
  have dφ : spatialD f.φ z i = (spatialD (fieldJet f) z i).2.1.1 :=
    congrArg (fun L : SpaceTime →L[ℝ] Plane => L (direction i)) (φ.hasFDerivAt.comp z dj).fderiv
  unfold quiet
  rw [← dx, ← dφ]
  rfl

def localSource (κ e μ : ℝ) (j : OJet) : Fast :=
  source (represent (grad (continuumDensity κ e μ) j)) +
    ∑ i, incidence (axis i) (represent (hess (continuumDensity κ e μ) j (frozen j i)))

theorem matter_principal (κ e μ : ℝ) (f : Fields) (hf : RegularFields f) (z : SpaceTime) :
    extendedVelocity (continuumFlux κ e μ f) z = localSource κ e μ (fieldJet f z) +
      (∑ i, (principal κ e μ (fieldJet f z) (axis i) (project (spatialD (fieldJet f) z i))).2) := by
  rw [euler_reduced κ e μ f hf z, localSource]
  simp only [quiet_frozen f hf z]
  exact add_right_comm _ _ _

#print axioms quiet_frozen
#print axioms matter_principal

#print axioms gravity_drop
#print axioms euler_reduced
end EMKG.Full.MatterSymbol

