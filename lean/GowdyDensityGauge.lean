import GowdyDensityModel
import GowdyDensityKinetic
import GowdyCurvatureTangent

/-! Shift transport and primary gauge momenta at the plane-symmetric jet. -/
noncomputable section
namespace EMKG.Full.Geometry.Gowdy
open Physical ScalarVariation
open scoped Matrix ContDiff
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

private def transportVar (X P H W : V) (Y T : Axis → V) :=
  sum fun i => sum fun j => sum fun a => affineQ P W i j *
    (affineShift X H a*affineQ (Y a) (T a) i j +
     affineQ X H a j*affineShift (Y i) (T i) a + affineQ X H i a*affineShift (Y j) (T j) a)

private theorem transport_curve (X P H W : V) (Y T : Axis → V) (r : ℝ) :
    (transportVar X P H W Y T).curve r = transport (X+r • H) (P+r • W) (fun i=>Y i+r • T i) := by
  simp [transportVar,transport,affineQ_curve]

private theorem shift_jet (m R k : ℝ) (i : Axis) : shift (jetX m R k i)=0 := by
  by_cases h : i=0 <;> simp [jetX,h,show shift 0=0 from rfl]

theorem transport_variation (κ m R s k : ℝ) (H W : V) (T : Axis → V)
    (hκ : κ≠0) (hm : 0 < m) (hr : 0 < R) :
    HasDerivAt (fun r : ℝ => transport (config m R+r • H) (mom κ m R s+r • W)
      (fun i => jetX m R k i+r • T i))
      (-2*k/κ*shift H 0 - 2/κ*shift (T 0) 0 - 2*(s+1/2)/κ*(shift (T 1) 1+shift (T 2) 2)) 0 := by
  let V := transportVar (config m R) (mom κ m R s) H W (jetX m R k) T
  rw [← show V.curve = _ from funext (transport_curve _ _ _ _ _ _)]
  apply V.tangent.congr_deriv
  simp (config := {decide := true}) [V,transportVar,affineQ,affineShift,shift_jet,q_jet,diag3,
    Matrix.diagonal_apply,Fin.sum_univ_three]
  field_simp
  ring

private def lapseBody (κ : ℝ) (X P : V) (Y : Axis → V) :=
  (∑ i,shift X i*N (Y i)) - κ*N X^2/(2*vol X)*tr X P + κ*N X^3/(8*vol X)*N P
private def shiftBody (κ : ℝ) (X P : V) (Y : Axis → V) (i : Axis) :=
  (∑ j,shift X j*shift (Y j) i) + N X^2*(∑ j,∑ k,inv X j k*gamma X Y i j k) -
  N X*(∑ j,inv X i j*N (Y j)) - κ*N X^3/(2*vol X)*(∑ j,inv X i j*shift P j)

private theorem body_diff (κ : ℝ) (X P H W : V) (Y T : Axis → V) (hd : 0 < (q X).det) :
    let L := fun r : ℝ => X+r • H
    let U := fun r : ℝ => P+r • W
    let B := fun (r:ℝ) (i:Axis) => Y i+r • T i
    DifferentiableAt ℝ (fun r => lapseBody κ (L r) (U r) (B r)) 0 ∧
      ∀ i, DifferentiableAt ℝ (fun r => shiftBody κ (L r) (U r) (B r) i) 0 := by
  intro L U B
  have x : ContDiffAt ℝ ∞ L 0 := by dsimp [L]; fun_prop
  have p : ContDiffAt ℝ ∞ U 0 := by dsimp [U]; fun_prop
  have b : ContDiffAt ℝ ∞ B 0 := contDiffAt_pi.mpr fun _ => by dsimp [B]; fun_prop
  have h : 0 < (q (L 0)).det := by simpa [L] using hd
  have n := cd_N x
  have np := cd_N p
  have sh := cd_shift x
  have sp := cd_shift p
  have un (i : Axis) := cd_N (contDiffAt_pi.mp b i)
  have st (i : Axis) := cd_shift (contDiffAt_pi.mp b i)
  have qx := cd_q x
  have qp := cd_q p
  have vol := cd_vol x h
  have vp : 0 < Physical.vol (L 0) := Real.sqrt_pos.mpr h
  have inv := cd_inv x h
  have G := Shear.gammaRegular x b h
  constructor
  · apply ContDiffAt.differentiableAt (n := ∞) _ (by simp)
    unfold lapseBody tr mix
    fun_prop (disch := positivity)
  · intro i
    apply ContDiffAt.differentiableAt (n := ∞) _ (by simp)
    unfold shiftBody
    fun_prop (disch := positivity)

theorem driver_variation (κ m R s k : ℝ) (H W : V) (T : Axis → V)
    (hκ : κ≠0) (hm : 0 < m) (hr : 0 < R) :
    HasDerivAt (fun r : ℝ => driver κ (config m R+r • H) (mom κ m R s+r • W)
      (fun i => jetX m R k i+r • T i)) (m*R*(1+s)*N W) 0 := by
  let X := config m R
  let P := mom κ m R s
  let Y := jetX m R k
  have hd : 0 < (q X).det := by rw [det_config]; positivity
  obtain ⟨hl,hs⟩ := body_diff κ X P H W Y T hd
  have lp := (affineN P W).tangent.fun_mul hl.hasDerivAt
  have sp := HasDerivAt.fun_sum (u:=Finset.univ) fun i _ =>
    (affineShift P W i).tangent.fun_mul (hs i).hasDerivAt
  have D := lp.fun_add sp
  have N0 : N P=0 := rfl
  have S0 : shift P=0 := shift_packInitial _ _ _
  have trP : tr X P= -(2*s+2)/κ := by
    have h := (kinetic_values κ m R s H W hκ hm.ne' hr.ne').1
    change (traceVar X P H W).value = _ at h
    rw [←(traceVar X P H W).atZero,traceVar_curve] at h
    simpa using h
  have lval : lapseBody κ X P Y=m*R*(1+s) := by
    simp only [lapseBody,trP,N0,X,shift_config,Pi.zero_apply,zero_mul,Finset.sum_const_zero,
      N_config,vol_config _ _ hm hr,mul_zero,add_zero,zero_sub]
    field_simp
    ring
  have invv (i j : Axis) : inv (config m R) i j=diag3 ((m^2)⁻¹) R⁻¹ R⁻¹ i j := by
    rw [Physical.inv,inverse_config _ _ hm.ne' hr.ne']
  have sval (i : Axis) : shiftBody κ X P Y i=0 := by
    fin_cases i <;>
      simp (config := {decide := true}) [shiftBody,S0,X,Y,gamma_base _ _ _ hm hr,n_jet,invv,
        Fin.sum_univ_three,diag3,Matrix.diagonal_apply]
    field_simp
    ring
  apply D.congr_deriv
  simp only [zero_smul,add_zero,affineN_curve,affineShift_curve,N0,S0,Pi.zero_apply,
    zero_mul,lval,sval,mul_zero,Finset.sum_const_zero]
  change N W * (m*R*(1+s)) = _
  ring

end EMKG.Full.Geometry.Gowdy
