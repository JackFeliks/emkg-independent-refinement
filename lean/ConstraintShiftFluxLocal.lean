import ConstraintBrackets
import HomogeneousLaw

/-! Independent local variations in shift and shift-gradient slots on a
general slice. The gauge driver is retained, including the primary momenta
and advection by a nonconstant shift. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM.ShiftFlux
open Physical Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

def basis (j : Axis) : V := packInitial ((0:Mat),0,Pi.single j 1)

def xTest (j : Axis) : OJet := ((basis j,0,0,0),0)
def yTest (a j : Axis) : OJet := ((0,0,Pi.single a (basis j),0),0)

private theorem basis_inner (X : V) (j : Axis) : ⟪X,basis j⟫ = shift X j := by
  fin_cases j <;> simp [basis,packInitial,bounded,PiLp.inner_apply,RCLike.inner_apply,
    Fin.sum_univ_succ,shift]

theorem x_work (g : OJet) (j : Axis) : odot g (xTest j) = shift g.1.1 j := by
  simp [odot,xTest,dot,basis_inner]

theorem y_work (g : OJet) (a j : Axis) :
    odot g (yTest a j) = shift (g.1.2.2.1 a) j := by
  have E : (∑ i, ⟪g.1.2.2.1 i,(Pi.single a (basis j) : Axis → V) i⟫) =
      ⟪g.1.2.2.1 a,basis j⟫ := by
    rw [Finset.sum_eq_single a]
    · rw [Pi.single_eq_same]
    · intro i _ hi
      rw [Pi.single_eq_of_ne hi,inner_zero_right]
    · simp
  simp [odot,yTest,dot,E,basis_inner]

def varied (Y : Axis → V) (a j : Axis) (r : ℝ) : Axis → V := Y + r • (Pi.single a (basis j) : Axis → V)

private theorem qX (X : V) (j : Axis) (r : ℝ) : q (X+r • basis j) = q X := by
  have E (W : V) : q (X+r • W) = q X + r • q W := by
    ext i k
    simp [q,add_div,mul_div_assoc]
  rw [E,basis,q_packInitial 0 (by simp)]
  simp

private theorem NX (X : V) (j : Axis) (r : ℝ) : N (X+r • basis j) = N X := by
  change N X+r*0=_
  ring

private theorem shiftX (X : V) (j : Axis) (r : ℝ) (i : Axis) :
    shift (X+r • basis j) i = shift X i + if i=j then r else 0 := by
  change shift X i + r*shift (basis j) i = _
  rw [basis,shift_packInitial]
  simp [Pi.single_apply]

private theorem qY (Y : Axis → V) (a j : Axis) (r : ℝ) (i : Axis) :
    q (varied Y a j r i) = q (Y i) := by
  by_cases h : i=a
  · subst i
    simp [varied,qX]
  · simp [varied,h]

private theorem NY (Y : Axis → V) (a j : Axis) (r : ℝ) (i : Axis) :
    N (varied Y a j r i) = N (Y i) := by
  by_cases h : i=a
  · subst i
    simp [varied,NX]
  · simp [varied,h]

private theorem shiftY (Y : Axis → V) (a j : Axis) (r : ℝ) (i k : Axis) :
    shift (varied Y a j r i) k =
      shift (Y i) k + if i=a then (if k=j then r else 0) else 0 := by
  by_cases h : i=a
  · subst i
    simp [varied,shiftX]
  · simp [varied,h]

private theorem sumX (X : V) (j : Axis) (r : ℝ) (F : Axis → ℝ) :
    (∑ i, shift (X+r • basis j) i * F i) = (∑ i, shift X i * F i) + r * F j := by
  simp [shiftX,add_mul,Finset.sum_add_distrib,ite_mul]

private theorem sumY (X : V) (Y : Axis → V) (a j : Axis) (r : ℝ) (k : Axis) :
    (∑ i, shift X i * shift (varied Y a j r i) k) =
      (∑ i, shift X i * shift (Y i) k) + if k=j then shift X a*r else 0 := by
  simp [shiftY,mul_add,Finset.sum_add_distrib,mul_ite]

private theorem transportX (X P : V) (Y : Axis → V) (j : Axis) (r : ℝ) :
    transport (X+r • basis j) P Y =
      transport X P Y + r*(∑ i, ∑ l, q P i l * q (Y j) i l) := by
  have E (i l : Axis) :
      (∑ k, q P i l * (shift (X+r • basis j) k * q (Y k) i l +
        q X k l * shift (Y i) k + q X i k * shift (Y l) k)) =
      (∑ k, q P i l * (shift X k * q (Y k) i l +
        q X k l * shift (Y i) k + q X i k * shift (Y l) k)) + r*(q P i l*q (Y j) i l) := by
    simp only [← Finset.mul_sum,Finset.sum_add_distrib,sumX]
    ring
  simp only [transport,qX,E,Finset.sum_add_distrib,Finset.mul_sum]

private theorem transportY (X P : V) (Y : Axis → V) (a j : Axis) (r : ℝ) :
    transport X P (varied Y a j r) = transport X P Y + r*(2*(q P*q X) a j) := by
  have E (i l : Axis) :
      (∑ k, q P i l * (shift X k * q (Y k) i l +
        q X k l * shift (varied Y a j r i) k + q X i k * shift (varied Y a j r l) k)) =
      (∑ k, q P i l * (shift X k * q (Y k) i l +
        q X k l * shift (Y i) k + q X i k * shift (Y l) k)) +
      (if i=a then q P i l * (q X j l*r) else 0) +
      (if l=a then q P i l * (q X i j*r) else 0) := by
    simp only [← Finset.mul_sum,Finset.sum_add_distrib,shiftY,mul_add,mul_ite,mul_zero,
      Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    by_cases h : i=a <;> by_cases k : l=a <;> simp [h,k] <;> ring
  have sym (A : V) (i k : Axis) : q A i k = q A k i := congrFun (congrFun (q_symmetric A) k) i
  simp only [transport,qY,E,Finset.sum_add_distrib]
  simp only [Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib,Matrix.mul_apply,Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [sym X j i,sym P i a]; ring

private theorem driverX (κ : ℝ) (X P : V) (Y : Axis → V) (j : Axis) (r : ℝ) :
    driver κ (X+r • basis j) P Y = driver κ X P Y +
      r*(N P*N (Y j) + ∑ i, shift P i*shift (Y j) i) := by
  simp only [driver,NX,vol,inv,Physical.gamma,tr,mix,qX,sumX]
  have E (i : Axis) (x y z s : ℝ) :
      shift P i * ((x + r * shift (Y j) i)+y-z-s) =
      shift P i * (x+y-z-s) + r * (shift P i * shift (Y j) i) := by ring
  simp only [E,Finset.sum_add_distrib,← Finset.mul_sum]
  ring

private theorem driverY (κ : ℝ) (X P : V) (Y : Axis → V) (a j : Axis) (r : ℝ) :
    driver κ X P (varied Y a j r) = driver κ X P Y + r*(shift X a*shift P j) := by
  simp only [driver,NY,Physical.gamma,qY,sumY]
  have E (i : Axis) (x y z s : ℝ) :
      shift P i * ((x + (if i=j then shift X a*r else 0))+y-z-s) =
      shift P i * (x+y-z-s) + (if i=j then shift P i * (shift X a*r) else 0) := by
    split <;> ring
  simp [E,Finset.sum_add_distrib]
  ring

def xCoefficient (e : ℝ) (J : OJet) (j : Axis) :=
  let P := J.1.2.1
  let Y := J.1.2.2.1
  (∑ i, ∑ k, q P i k * q (Y j) i k) +
    (N P*N (Y j) + ∑ i, shift P i*shift (Y j) i) +
    ((∑ k, J.2.2.1.2 k * J.2.2.2.2 j k) +
      dot J.2.1.2 (chargedD e (J.2.2.1.1 j) J.2.1.1 (J.2.2.2.1.2 j)))

theorem x_line (κ e μ : ℝ) (J : OJet) (j : Axis) (r : ℝ) :
    continuumDensity κ e μ (J + r • xTest j) =
      continuumDensity κ e μ J + r*xCoefficient e J j := by
  have E : J + r • xTest j = ((J.1.1+r • basis j,J.1.2),J.2) := by
    rcases J with ⟨⟨X,P,Y,Z⟩,s⟩
    simp [xTest]
  rw [E]
  simp only [continuumDensity,transportX,driverX,sumX,kinetic,curvature,Physical.gamma,K,
    vol,inv,tr,mix,qX,NX,xCoefficient]
  ring

theorem y_line (κ e μ : ℝ) (J : OJet) (a j : Axis) (r : ℝ) :
    continuumDensity κ e μ (J + r • yTest a j) =
      continuumDensity κ e μ J + r*(2*(q J.1.2.1*q J.1.1) a j+shift J.1.1 a*shift J.1.2.1 j) := by
  have E : J + r • yTest a j = ((J.1.1,J.1.2.1,varied J.1.2.2.1 a j r,J.1.2.2.2),J.2) := by
    rcases J with ⟨⟨X,P,Y,Z⟩,s⟩
    simp [yTest,varied]
  rw [E]
  simp only [continuumDensity,transportY,driverY,curvature,Physical.gamma,K,qY,NY]
  ring

variable {f : Fields}

theorem fluxX (κ e μ : ℝ) (hf : RegularFields f) (j : Axis) (z : SpaceTime) :
    shift (continuumFlux κ e μ f z).1.1 j = xCoefficient e (fieldJet f z) j := by
  have A := homogeneous_line_change _ _ (xTest j)
    ((continuumDensity_smooth κ e μ f hf z).differentiableAt (by simp))
  simp_rw [x_line] at A
  rw [← x_work,continuumFlux,represent_pair]
  exact A.unique ((((hasDerivAt_id' (0:ℝ)).mul_const _).const_add _).congr_deriv (by simp))

theorem fluxY (κ e μ : ℝ) (hf : RegularFields f) (a j : Axis) (z : SpaceTime) :
    shift ((continuumFlux κ e μ f z).1.2.2.1 a) j =
      2*(q (f.P z)*q (f.X z)) a j + beta f a z*πB f j z := by
  have A := homogeneous_line_change _ _ (yTest a j)
    ((continuumDensity_smooth κ e μ f hf z).differentiableAt (by simp))
  simp_rw [y_line] at A
  rw [← y_work,continuumFlux,represent_pair]
  exact A.unique ((((hasDerivAt_id' (0:ℝ)).mul_const _).const_add _).congr_deriv (by
    simp [fieldJet,beta,πB]))

#print axioms fluxX
#print axioms fluxY
end EMKG.Full.Geometry.Charged.Jets.ADM.ShiftFlux
