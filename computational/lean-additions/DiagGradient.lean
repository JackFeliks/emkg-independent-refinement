import DiagSpeed
import DiagSlopes
noncomputable section
namespace EMKG.Branch
open EMKG.Full EMKG.Full.Geometry EMKG.Full.Geometry.Charged
open Physical ScalarVariation Gowdy Hamilton Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 24576


/-- Directional variation of the unrestricted homogeneous Hamiltonian.
The lapse momentum at the stage need not vanish. -/
theorem pointD_variation (a m n s φ p : ℝ) (ha : 0 < a) (U : CanonicalPoint) :
    HasDerivAt (fun r : ℝ => homogeneousH 3 1 (1/2) (pointD a m n s φ p + r • U))
      (pointOmega (velD a m n s φ p) U) 0 := by
  let X := diagPack a a a n
  let P := diagPack m m m s
  let H := U.1.1
  let W := U.1.2
  have hd : 0 < (q X).det := by rw [detD]; positivity
  let v := volumeVar X H hd
  obtain ⟨v0,v1⟩ := iso_volume a n ha H hd
  change v.value = volD a at v0
  change v.slope = volD a / (2*a)*trD H at v1
  have hv := volD_pos ha
  have nz : v.value ≠ 0 := v0.symm ▸ hv.ne'
  let I := reciprocal v nz
  let Z := inverseVar X H hd
  let l := affineN X H
  let u := affineN P W
  let b := affineShift P W
  let A := const 3*coreVar X P H W + const (1/2)*material X 0 p U
  let B := potentialTerm Z 1 (1/2) 0 φ U
  let Q := const (-3/2)*I * traceVar X P H W * u
  let C := const (3/8)*I*u*u - const (3/2)*I*(sum fun i => b i * (sum fun j => Z i j * b j))
  let T := shiftTerm X 1 0 φ p U
  let Y := l*I*A + l*v*B + (l*l*Q + l*l*l*C + T)
  have curves : Y.curve = fun r : ℝ => homogeneousH 3 1 (1/2) (pointD a m n s φ p + r • U) := by
    funext r
    rw [hamilton_split]
    simp only [normal,homogeneousNormalConstraint,charged_square]
    simp only [drive,primary,lapseQuadratic,
      lapseCubic,tangentialConstraint,scalarCharge,charge,pointD,Prod.fst_add,Prod.snd_add,
      Prod.smul_fst,Prod.smul_snd,Pi.add_apply,Pi.smul_apply,smul_eq_mul,zero_add,dot,
      Y,l,I,A,v,B,Z,H,W,Q,C,u,b,T,shiftTerm,X,P,reciprocal,material,normVar,potentialTerm,sqPair,
      curve_add,curve_mul,curve_sum,curve_const,curve_affine,curve_sub,affineN_curve,volumeVar_curve,
      inverseVar_curve,affineQ_curve,coreVar_curve,traceVar_curve,affineShift_curve]
    simp only [mul_assoc]
    ring
  rw [← curves]
  apply Y.tangent.congr_deriv
  obtain ⟨t0,t1,c0,c1⟩ := iso_kinetic a m n s H W
  obtain ⟨a0,a1⟩ := iso_material X p U
  obtain ⟨b0,b1⟩ := iso_potential Z φ U
  change (traceVar X P H W).value = _ at t0
  change (traceVar X P H W).slope = _ at t1
  change (coreVar X P H W).value = _ at c0
  change (coreVar X P H W).slope = _ at c1
  change B.value = _ at b0
  change B.slope = _ at b1
  have ts : T.slope = 0 := by simp [T,shiftTerm,affineShift,X,diagPack]
  have bv (i) : (b i).value = 0 := congrFun (shift_packInitial _ _ _) i
  have ln : l.value=n := rfl
  have un : u.value=s := rfl
  have ls : l.slope=N H := rfl
  have us : u.slope=N W := rfl
  change Y.slope = _
  rw [velD,workD]
  simp only [Y,A,Q,C,ts,t0,t1,c0,c1,slope_add,value_add,slope_const,slope_mul,value_mul,slope_sub,value_sub,
    slope_sum,value_sum,ln,un,ls,us,bv,zero_mul,mul_zero,zero_add,add_zero,sub_zero,
    Finset.sum_const_zero,I,reciprocal,v0,v1,value_const,a0,a1,b0,b1]
  dsimp only [H,W,velQ,velM,velN,velS,numD]
  field_simp
  ring

end EMKG.Branch
