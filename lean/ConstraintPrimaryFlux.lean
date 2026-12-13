import ConstraintBase
import HomogeneousLaw

/-! Primary coordinates of the full density gradient on a Euclidean
initial slice. Only lapse, shift and their independent spatial gradients
are varied. No matter homogeneity or vanishing magnetic field is used. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Physical Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

namespace Primary
def probe (l : ℝ) (s : Spatial) : V :=
  WithLp.toLp 2 ![0,0,0,0,0,0,l,s 0,s 1,s 2]

private theorem probe_q (X : V) (l : ℝ) (s : Spatial) (r : ℝ) :
    q (X + r • probe l s) = q X := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [q,index,probe]

private theorem probe_shift (X : V) (l : ℝ) (s : Spatial) (r : ℝ) (i : Axis) :
    shift (X + r • probe l s) i = shift X i + r*s i := by
  fin_cases i <;> rfl

private theorem probe_inner (X : V) (l : ℝ) (s : Spatial) :
    ⟪X,probe l s⟫ = N X*l + ∑ j, shift X j * s j := by
  simp [probe,PiLp.inner_apply,RCLike.inner_apply,Fin.sum_univ_succ,N,shift]
  ring

def test (l : ℝ) (s : Spatial) (i : Axis) (m : ℝ) (b : Spatial) : OJet :=
  ((probe l s,0,Pi.single i (probe m b),0),0)

private theorem work (g : OJet) (l : ℝ) (s : Spatial) (i : Axis) (m : ℝ) (b : Spatial) :
    odot g (test l s i m b) = N g.1.1*l + (∑ j, shift g.1.1 j*s j) +
      (N (g.1.2.2.1 i)*m + ∑ j, shift (g.1.2.2.1 i) j * b j) := by
  have E : (∑ j, ⟪g.1.2.2.1 j,(Pi.single i (probe m b) : Axis → V) j⟫) =
      ⟪g.1.2.2.1 i,probe m b⟫ := by
    rw [Finset.sum_eq_single i]
    · rw [Pi.single_eq_same]
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj,inner_zero_right]
    · simp
  simp [odot,test,dot,E,probe_inner]

def varied (i : Axis) (m : ℝ) (b : Spatial) (r : ℝ) : Axis → V :=
  r • Pi.single i (probe m b)

private theorem varied_q (i : Axis) (m : ℝ) (b : Spatial) (r : ℝ) (k : Axis) :
    q (varied i m b r k) = 0 := by
  by_cases h : k=i
  · subst k
    simpa [varied,show q (0:V) = 0 by ext; simp [q]] using probe_q 0 m b r
  · ext a c
    simp [varied,Pi.single_eq_of_ne h,q]

private theorem varied_shift (i : Axis) (m : ℝ) (b : Spatial) (r : ℝ) (k j : Axis) :
    shift (varied i m b r k) j = if k=i then r*b j else 0 := by
  by_cases h : k=i
  · subst k
    simpa [varied,show shift (0:V) = 0 from rfl] using probe_shift 0 m b r j
  · simp [varied,h,shift]

private theorem varied_curvature (κ : ℝ) (X : V) (i : Axis) (m : ℝ) (b : Spatial) (r : ℝ) :
    curvature κ X (varied i m b r) = 0 := by
  have G (a c d : Axis) : Physical.gamma X (varied i m b r) a c d = 0 := by
    simp [Physical.gamma,varied_q]
  simp [curvature,G]

private theorem varied_transport (X P : V) (hx : q X = 1)
    (i : Axis) (m : ℝ) (b : Spatial) (r : ℝ) :
    transport X P (varied i m b r) = ∑ j, (2*q P i j)*(r*b j) := by
  have sym (a c : Axis) : q P a c = q P c a := congrFun (congrFun (q_symmetric P) c) a
  have K (a c : Axis) :
      (∑ k, q P a c * (shift X k * q (varied i m b r k) a c +
        q X k c * shift (varied i m b r a) k + q X a k * shift (varied i m b r c) k)) =
        q P a c * (if a=i then r*b c else 0) + q P c a * (if c=i then r*b a else 0) := by
    rw [← Finset.mul_sum,sym c a]
    simp [varied_q,hx,Matrix.one_apply,Finset.sum_add_distrib,ite_mul,mul_add,varied_shift]
  simp only [transport,K,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun a c => q P c a * (if c=i then r*b a else 0))]
  simp [mul_ite,← Finset.sum_add_distrib,two_mul,add_mul]

structure Slice (f : Fields) : Prop where
  flat : ∀ z, q (f.X z) = 1
  lapse : ∀ z, N (f.X z) = 1
  shiftX : ∀ z, shift (f.X z) = 0
  grad : ∀ z, spatialD f.X z = 0
  zero : ∀ z, primaryZero f z

variable {f : Fields}

theorem Slice.volume (h : Slice f) (z : SpaceTime) : vol (f.X z) = 1 := by
  simp [vol,h.flat]

private theorem density_line (κ e μ : ℝ) (h : Slice f) (z : SpaceTime)
    (l : ℝ) (s : Spatial) (i : Axis) (m : ℝ) (b : Spatial) (r : ℝ) :
    continuumDensity κ e μ (fieldJet f z + r • test l s i m b) =
      (1+r*l) * (kinetic κ (f.X z) (f.P z) + normalMatterEnergy e μ f z) +
        (∑ j, (r*s j)*matterMomentum e f j z) + ∑ j, (2*q (f.P z) i j)*(r*b j) := by
  have E : fieldJet f z + r • test l s i m b =
      ((f.X z + r • probe l s,f.P z,varied i m b r,0),(fieldJet f z).2) := by
    simp [test,fieldJet,h.grad,varied]
  have V0 : vol (f.X z+r • probe l s) = 1 := by simp [vol,probe_q,h.flat]
  have I (a c : Axis) : inv (f.X z+r • probe l s) a c = inv (f.X z) a c :=
    by simp only [inv,probe_q]
  have A : N (f.X z+r • probe l s) = 1+r*l := by
    change N (f.X z)+r*l=_
    rw [h.lapse]
  have D (X : V) (Y : Axis → V) : driver κ X (f.P z) Y = 0 := by
    simp [driver,(h.zero z).1,(h.zero z).2]
  have K : kinetic κ (f.X z+r • probe l s) (f.P z) =
      (1+r*l) * kinetic κ (f.X z) (f.P z) := by
    simp only [kinetic,V0,h.volume,A,h.lapse,tr,mix,probe_q]
    ring
  have T := varied_transport (f.X z+r • probe l s) (f.P z)
    ((probe_q _ _ _ _).trans (h.flat z)) i m b r
  rw [E]
  simp only [continuumDensity,fieldJet,K,varied_curvature,T,D,A,V0,I,probe_q,probe_shift,
    h.shiftX,Pi.zero_apply,zero_add,add_zero,normalMatterEnergy,matterMomentum,h.volume,div_one]
  ring

theorem work_identity (κ e μ : ℝ) (hf : RegularFields f) (h : Slice f) (z : SpaceTime)
    (l : ℝ) (s : Spatial) (i : Axis) (m : ℝ) (b : Spatial) :
    let g := continuumFlux κ e μ f z
    N g.1.1*l + (∑ j, shift g.1.1 j*s j) +
      (N (g.1.2.2.1 i)*m + ∑ j, shift (g.1.2.2.1 i) j * b j) =
    l * (kinetic κ (f.X z) (f.P z) + normalMatterEnergy e μ f z) +
      (∑ j, s j * matterMomentum e f j z) + ∑ j, (2*q (f.P z) i j)*b j := by
  dsimp only
  rw [← work,continuumFlux,represent_pair]
  have H := homogeneous_line_change _ _ (test l s i m b)
    ((continuumDensity_smooth κ e μ f hf z).differentiableAt (by simp))
  simp_rw [density_line κ e μ h] at H
  let R := hasDerivAt_id' (0:ℝ)
  let A := ((R.mul_const l).const_add 1).mul_const
    (kinetic κ (f.X z) (f.P z) + normalMatterEnergy e μ f z)
  have B := HasDerivAt.fun_sum (u:=Finset.univ) fun j _ =>
    (R.mul_const (s j)).mul_const (matterMomentum e f j z)
  have C := HasDerivAt.fun_sum (u:=Finset.univ) fun j _ =>
    (R.mul_const (b j)).const_mul (2*q (f.P z) i j)
  exact H.unique (((A.fun_add B).fun_add C).congr_deriv (by simp))

theorem flux_value (κ e μ : ℝ) (hf : RegularFields f) (h : Slice f) (z : SpaceTime) :
    let g := continuumFlux κ e μ f z
    N g.1.1 = kinetic κ (f.X z) (f.P z) + normalMatterEnergy e μ f z ∧
    (∀ j, shift g.1.1 j = matterMomentum e f j z) ∧
    (∀ i, N (g.1.2.2.1 i) = 0) ∧
    (∀ i j, shift (g.1.2.2.1 i) j = 2*q (f.P z) i j) := by
  refine ⟨?_,?_,?_,?_⟩
  · simpa using work_identity κ e μ hf h z 1 0 0 0 0
  · intro j
    simpa [Pi.single_apply,ite_mul,mul_ite] using work_identity κ e μ hf h z 0 (Pi.single j 1) 0 0 0
  · intro i
    simpa using work_identity κ e μ hf h z 0 0 i 1 0
  · intro i j
    simpa [Pi.single_apply,mul_ite] using work_identity κ e μ hf h z 0 0 i 0 (Pi.single j 1)

#print axioms flux_value
end Primary
end EMKG.Full.Geometry.Charged.Jets
