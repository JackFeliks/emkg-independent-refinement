import GowdyDifferential
import GowdyDensityModel

noncomputable section
namespace EMKG.Full.Geometry.Gowdy
open Physical Set
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 1500000

def diagPack (a b c l : ℝ) : V := packInitial (diag3 a b c,l,0)

private theorem diagPack_smooth {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {a b c l : B → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hc : ContDiff ℝ ∞ c) (hl : ContDiff ℝ ∞ l) :
    ContDiff ℝ ∞ (fun z => diagPack (a z) (b z) (c z) (l z)) := by
  apply packInitial.contDiff.comp
  apply ContDiff.prodMk _ (hl.prodMk contDiff_const)
  apply contDiff_pi.mpr; intro i; apply contDiff_pi.mpr; intro j
  fin_cases i <;> fin_cases j <;> first | exact ha | exact hb | exact hc | exact contDiff_const

theorem diagPack_deriv {a b c l : ℝ → ℝ} {a' b' c' l' t : ℝ}
    (A : HasDerivAt a a' t) (B : HasDerivAt b b' t) (C : HasDerivAt c c' t) (L : HasDerivAt l l' t) :
    HasDerivAt (fun r => diagPack (a r) (b r) (c r) (l r)) (diagPack a' b' c' l') t := by
  apply packInitial.hasFDerivAt.comp_hasDerivAt t
  apply HasDerivAt.prodMk _ (L.prodMk (hasDerivAt_const _ _))
  apply hasDerivAt_pi.mpr; intro i; apply hasDerivAt_pi.mpr; intro j
  fin_cases i <;> fin_cases j <;> first | exact A | exact B | exact C | exact hasDerivAt_const _ _

theorem diagPack_inner (a b c l : ℝ) (W : V) :
    ⟪diagPack a b c l,W⟫ = a*q W 0 0 + b*q W 1 1 + c*q W 2 2 + l*N W := by
  simp [diagPack,diag3,packInitial,bounded,PiLp.inner_apply,RCLike.inner_apply,Fin.sum_univ_succ,q,index,N]
  ring

theorem rad_periodic : FieldPeriodic rad := fun _ _ _ _ => rfl
namespace Profile
variable {κ : ℝ} (d : Profile κ)
theorem regular (hk : κ ≠ 0) : RegularFields d.fields := by
  have sm : ContDiff ℝ ∞ d.m := d.smoothU.exp
  have sr := smooth_rad
  have sv := smooth_dt d.smoothU
  have nz (z : SpaceTime) : d.m z ≠ 0 := (Real.exp_pos _).ne'
  have nr (z : SpaceTime) : rad z ≠ 0 := (Real.exp_pos _).ne'
  have wx : ContDiff ℝ ∞ (fun z => -1/(κ*(d.m z)^2)) :=
    contDiff_const.div (contDiff_const.mul (sm.pow 2)) (fun z => mul_ne_zero hk (pow_ne_zero _ (nz z)))
  have wy : ContDiff ℝ ∞ (fun z => -(dt d.u z+1/2)/(κ*rad z)) :=
    (sv.add contDiff_const).neg.div (contDiff_const.mul sr) (fun z => mul_ne_zero hk (nr z))
  exact ⟨diagPack_smooth (sm.pow 2) sr sr (sm.mul sr),diagPack_smooth wx wy wy contDiff_const,
    fun _ => contDiff_const,d.smoothPhi.prodMk contDiff_const,fun _ => contDiff_const,
    (smooth_dt d.smoothPhi).prodMk contDiff_const,fun z => (metric_positive _ _ (Real.exp_pos _) (Real.exp_pos _)).det_pos,
    fun z => mul_pos (Real.exp_pos _) (Real.exp_pos _)⟩

theorem periodic : PeriodicFields d.fields := by
  have pm : FieldPeriodic d.m := fun t x y h => congrArg Real.exp (d.periodicU t x y h)
  have ps := field_derivative_periodic d.smoothU d.periodicU timeAxis
  have pp := field_derivative_periodic d.smoothPhi d.periodicPhi timeAxis
  exact ⟨fun t x y h => congrArg₂ config (pm t x y h) (rad_periodic t x y h),
    fun t x y h => by change mom κ _ _ _ = mom κ _ _ _; rw [pm t x y h,show dt d.u (t,x)=dt d.u (t,y) from ps t x y h]; rfl,
    fun _ _ _ _ _ => rfl,fun t x y h => congrArg (fun v : ℝ => (v,(0:ℝ))) (d.periodicPhi t x y h),
    fun _ _ _ _ _ => rfl,fun t x y h => congrArg (fun v : ℝ => (v,(0:ℝ))) (pp t x y h)⟩

theorem line_m (z v : SpaceTime) :
    HasDerivAt (fun r : ℝ => d.m (z+r • v)) (d.m z*fderiv ℝ d.u z v) 0 := by
  simpa only [m,zero_smul,add_zero] using (line_derivative d.smoothU z v).exp

theorem config_direction (hk : κ ≠ 0) (z v : SpaceTime) :
    fderiv ℝ d.fields.X z v = diagPack (2*(d.m z)^2*fderiv ℝ d.u z v)
      (rad z*v.1) (rad z*v.1) (d.m z*rad z*(fderiv ℝ d.u z v+v.1)) := by
  have m' := d.line_m z v
  have R' := line_derivative smooth_rad z v
  rw [rad_direction] at R'
  have L := diagPack_deriv (m'.pow 2) R' R' (m'.fun_mul R')
  have E := (line_derivative (d.regular hk).X z v).unique L
  simp only [zero_smul,add_zero] at E
  rw [E]
  congr 1 <;> ring

theorem spatial_jet (hk : κ ≠ 0) (z : SpaceTime) :
    spatialD d.fields.X z = jetX (d.m z) (rad z) (dx d.u z) := by
  funext i
  rw [spatialD,d.config_direction hk]
  change diagPack _ (_*0) (_*0) (_*(spatialD d.u z i+0)) = _
  by_cases h : i=0
  · subst i; simp [jetX,diagPack,dx,spatialD]
  · simp [jetX,h,show fderiv ℝ d.u z (direction i)=0 from d.inactiveU z i h,d.inactiveU z i h,diagPack,diag3]
    exact packInitial.map_zero

theorem spatial_phi (z : SpaceTime) (i : Axis) :
    spatialD d.fields.φ z i = (if i=0 then dx d.φ z else 0,0) := by
  have h := (line_derivative (d.smoothPhi.prodMk (contDiff_const (c := (0:ℝ)))) z (direction i)).unique
    ((line_derivative d.smoothPhi z (direction i)).prodMk (hasDerivAt_const _ (0:ℝ)))
  change spatialD d.fields.φ z i = (spatialD d.φ z i,0) at h
  by_cases e : i=0
  · subst i; exact h
  · simpa only [if_neg e] using h.trans (congrArg (fun v : ℝ => (v,(0:ℝ))) (d.inactivePhi z i e))

theorem jet (hk : κ ≠ 0) (z : SpaceTime) : fieldJet d.fields z =
    modelJet κ (d.m z) (rad z) (dt d.u z) (dx d.u z) (d.φ z) (dt d.φ z) (dx d.φ z) := by
  simp only [fieldJet,modelJet,d.spatial_jet hk,funext (d.spatial_phi z)]
  simp [fields,spatialD,Pi.zero_def]

theorem time_X (hk : κ ≠ 0) (z : SpaceTime) :
    fderiv ℝ d.fields.X z timeAxis = diagPack (2*(d.m z)^2*dt d.u z)
      (rad z) (rad z) (d.m z*rad z*(dt d.u z+1)) := by
  simpa [dt,timeAxis] using d.config_direction hk z timeAxis

theorem time_P (hk : κ ≠ 0) (z : SpaceTime) :
    fderiv ℝ d.fields.P z timeAxis = diagPack (2*dt d.u z/(κ*(d.m z)^2))
      ((dt d.u z+1/2-dt (dt d.u) z)/(κ*rad z)) ((dt d.u z+1/2-dt (dt d.u) z)/(κ*rad z)) 0 := by
  have m' := d.line_m z timeAxis
  have R' := line_derivative smooth_rad z timeAxis
  have T := line_derivative (smooth_dt d.smoothU) z timeAxis
  have A := (hasDerivAt_const (0:ℝ) (-1:ℝ)).div ((m'.pow 2).const_mul κ)
    (by simp [m,hk,Real.exp_ne_zero])
  have B := (T.add_const (1/2:ℝ)).neg.div (R'.const_mul κ) (by simp [rad,hk,Real.exp_ne_zero])
  have E := (line_derivative (d.regular hk).P z timeAxis).unique
    (diagPack_deriv A B B (hasDerivAt_const (0:ℝ) (0:ℝ)))
  simp only [Pi.pow_apply,Pi.neg_apply,zero_smul,add_zero,rad_direction,show timeAxis.1=(1:ℝ) from rfl] at E
  rw [E]
  have mn : d.m z ≠ 0 := (Real.exp_pos _).ne'
  have rn : rad z ≠ 0 := (Real.exp_pos _).ne'
  unfold dt
  congr 1 <;> field_simp [hk,mn,rn] <;> ring
end Profile
end EMKG.Full.Geometry.Gowdy
