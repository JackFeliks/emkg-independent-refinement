import ChargedHamilton
import Uncapped

/-! A massive scalar in the homogeneous, isotropic sector. Both the
couplings and the matter mass are fixed. The parameter r is a signed
displacement from the exact midpoint, not the physical time. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.ExactTest
open Physical Set Gowdy Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 24576

def scale (u : ℝ) := 1 / (1 - u)

def node (c r : ℝ) : CanonicalPoint :=
  let d := 1 + r
  let w := -c * (1 + r/2) / 3
  ((diagPack d d d (1 + 3*r/2),diagPack w w w 0),
    (0,(2*c,0)),(0,(-r/2,0)))

def speed (c : ℝ) : CanonicalPoint :=
  ((diagPack c c c (3*c/2),diagPack (-c^2/6) (-c^2/6) (-c^2/6) 0),
    (0,(0,0)),(0,(-c/2,0)))

def state (c : ℝ) : Charged.State := ((0,0),(c/2,c),(0,0),(2*c,0))

theorem center_state (c : ℝ) : phase 3 (state c) = node c 0 := by
  simp [state,phase,node,m,R,Gowdy.config,moment,diagPack,along]
  ring_nf
  simp [Real.exp_zero]

theorem speed_eq (c : ℝ) : phaseRate 3 1 (1/2) (state c) = speed c := by
  simp [state,phaseRate,speed,m,R,along]
  ring_nf
  simp [Real.exp_zero]
  ring_nf

theorem center_variation (c : ℝ) (U : CanonicalPoint) :
    HasDerivAt (fun r : ℝ => homogeneousH 3 1 (1/2) (node c 0 + r • U))
      (pointOmega (speed c) U) 0 := by
  rw [← center_state,← speed_eq]
  apply phase_variation _ _ _ _ (by norm_num)
  simp [constraint,state,source,electric,interaction,mass,m,R]
  ring_nf
  simp [Real.exp_zero]
  ring

private theorem diag_affine (a b l n t : ℝ) :
    diagPack a a a l + t • diagPack b b b n =
      diagPack (a+t*b) (a+t*b) (a+t*b) (l+t*n) := by
  unfold diagPack
  rw [← map_smul,← map_add]
  apply congrArg packInitial
  refine Prod.ext ?_ (Prod.ext rfl (by simp))
  funext i j
  simp [diag3,Matrix.diagonal_apply]
  fin_cases i <;> fin_cases j <;> simp

theorem affine_node (c t : ℝ) : node c 0 + t • speed c = node c (t*c) := by
  simp only [node,speed,Prod.mk_add_mk,Prod.smul_mk,diag_affine]
  simp
  ring_nf
  simp

theorem halfstep (u : ℝ) (hu : u < 1/2) :
    (u*(1-u))*scale u = u := by
  unfold scale
  have a : 1-u ≠ 0 := by linarith
  field_simp

theorem chord (u : ℝ) (hu : u < 1/2) :
    mid (node (scale u) u) (node (scale u) (-u)) = node (scale u) 0 ∧
    node (scale u) u - node (scale u) (-u) = (2*u*(1-u)) • speed (scale u) := by
  let t := u*(1-u)
  have f := affine_node (scale u) t
  have g := affine_node (scale u) (-t)
  rw [neg_mul,show t*scale u = u from halfstep u hu] at g
  rw [show t*scale u = u from halfstep u hu] at f
  rw [← f,← g,mid,show 2*u*(1-u) = 2*t from by unfold t; ring]
  constructor <;> module

#print axioms center_variation
#print axioms chord
end EMKG.Full.Geometry.Charged.ExactTest
