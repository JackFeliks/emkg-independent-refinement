import HomogeneousCauchy
import Mathlib.Analysis.ODE.Gronwall

/-! Primary gauge momenta and secondary constraints for homogeneous Hamiltonian data.
The lapse and shift dependence is extracted before differentiating the density. -/
noncomputable section
namespace EMKG.Full.Geometry
open Set Filter Physical Repair.Midpoint Repair.Midpoint.Gauge
open scoped ContDiff RealInnerProductSpace
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 160000

def homogeneousNormalConstraint (κ e μ : ℝ) (a : CanonicalPoint) : ℝ :=
  let X := a.1.1
  let P := a.1.2
  let E := a.2.2.1
  let φ := a.2.1.2
  let p := a.2.2.2
  let w := fun i => chargedD e (a.2.1.1 i) φ 0
  κ / vol X * ((∑ i, ∑ j, mix X P i j * mix X P j i) - tr X P ^ 2 / 2) +
    ((∑ i, ∑ j, q X i j * E i * E j) + dot p p) / (2 * vol X) +
    vol X / 2 * ((∑ i, ∑ j, inv X i j * dot (w i) (w j)) + μ ^ 2 * dot φ φ)

def tangentialConstraint (e : ℝ) (a : CanonicalPoint) (i : Axis) : ℝ :=
  (e * a.2.1.1 i) * scalarCharge a

def lapseQuadratic (κ : ℝ) (a : CanonicalPoint) : ℝ :=
  -κ / (2 * vol a.1.1) * tr a.1.1 a.1.2 * N a.1.2

def lapseCubic (κ : ℝ) (a : CanonicalPoint) : ℝ :=
  κ / (8 * vol a.1.1) * N a.1.2 ^ 2 - κ / (2 * vol a.1.1) *
    ∑ i, shift a.1.2 i * ∑ j, inv a.1.1 i j * shift a.1.2 j

def gaugePolynomial (κ e μ : ℝ) (a : CanonicalPoint) (n : ℝ) (b : Axis → ℝ) : ℝ :=
  n * homogeneousNormalConstraint κ e μ a + (∑ i, b i * tangentialConstraint e a i) +
    n^2 * lapseQuadratic κ a + n^3 * lapseCubic κ a

theorem homogeneousH_polynomial (κ e μ : ℝ) (a : CanonicalPoint) :
    homogeneousH κ e μ a = gaugePolynomial κ e μ a (N a.1.1) (shift a.1.1) := by
  have qz (i j : Axis) : q 0 i j = 0 := by simp [q]
  have zd (i : Axis) : dot a.2.2.2 (chargedD e (a.2.1.1 i) a.2.1.2 0) = tangentialConstraint e a i := by
    unfold dot chargedD tangentialConstraint scalarCharge Repair.Midpoint.charge
    simp only [Prod.fst_zero,Prod.snd_zero]
    ring
  have factor (k : ℝ) (b c : Axis → ℝ) :
      ∑ i, b i * -(k * c i) = -k * (∑ i, b i * c i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [homogeneousH,zeroJet,continuumDensity,kinetic,curvature,transport,driver,gamma,
    Pi.zero_apply,qz,show N 0 = 0 from rfl,show shift 0 = 0 from rfl,mul_zero,zero_mul,sub_self,
    zero_div,Finset.sum_const_zero,zero_add,add_zero,zero_sub,zd,
    gaugePolynomial,homogeneousNormalConstraint,lapseQuadratic,lapseCubic,factor]
  ring

def gaugeVector (n : ℝ) (b : Axis → ℝ) : V :=
  WithLp.toLp 2 ![0,0,0,0,0,0,n,b 0,b 1,b 2]

def gaugeDirection (n : ℝ) (b : Axis → ℝ) : CanonicalPoint :=
  ((gaugeVector n b,0),0)

private theorem q_gauge (X : V) (n : ℝ) (b : Axis → ℝ) (r : ℝ) :
    q (X + r • gaugeVector n b) = q X := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [q,index,gaugeVector]

private theorem shift_gauge (X : V) (n : ℝ) (b : Axis → ℝ) (r : ℝ) :
    shift (X + r • gaugeVector n b) = fun i => shift X i + r * b i := by
  funext i; fin_cases i <;> rfl

theorem gaugeLine (κ e μ : ℝ) (a : CanonicalPoint) (n : ℝ) (b : Axis → ℝ) (r : ℝ) :
    homogeneousH κ e μ (a+r • gaugeDirection n b) =
      gaugePolynomial κ e μ a (N a.1.1 + r*n) (fun i => shift a.1.1 i + r*b i) := by
  rw [homogeneousH_polynomial]
  simp only [gaugeDirection,Prod.smul_mk,Prod.fst_add,Prod.snd_add,
    smul_zero,add_zero,shift_gauge,gaugePolynomial,
    homogeneousNormalConstraint,lapseQuadratic,lapseCubic,tangentialConstraint,scalarCharge,
    mix,tr,inv,vol,q_gauge]
  rfl


private theorem gauge_pair (F : CanonicalPoint) (n : ℝ) (b : Axis → ℝ) :
    pointOmega F (gaugeDirection n b) = -(N F.1.2*n + ∑ i, shift F.1.2 i * b i) := by
  simp [pointOmega,gaugeDirection,gaugeVector,PiLp.inner_apply,RCLike.inner_apply,
    Fin.sum_univ_succ,N,shift,dot]
  ring

theorem gauge_gradient (κ e μ : ℝ) {a : CanonicalPoint} (ha : a ∈ homogeneousChart)
    (n : ℝ) (b : Axis → ℝ) :
    -(N (reducedVelocity κ e μ a).1.2*n + ∑ i, shift (reducedVelocity κ e μ a).1.2 i * b i) =
      n * (homogeneousNormalConstraint κ e μ a + 2*N a.1.1*lapseQuadratic κ a +
        3*(N a.1.1)^2*lapseCubic κ a) + ∑ i, b i * tangentialConstraint e a i := by
  let L := N a.1.1
  let C := homogeneousNormalConstraint κ e μ a
  let Q := lapseQuadratic κ a
  let K := lapseCubic κ a
  let M := tangentialConstraint e a
  have E := reducedVelocity_work κ e μ ha (gaugeDirection n b)
  simp only [gaugeLine,gauge_pair,gaugePolynomial] at E
  have d : HasDerivAt (fun r : ℝ => L+r*n) n 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const n).const_add L
  have β (i : Axis) : HasDerivAt (fun r : ℝ => shift a.1.1 i+r*b i) (b i) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (b i)).const_add (shift a.1.1 i)
  have D := ((((d.mul_const C).fun_add (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (β i).mul_const (M i))).fun_add
    ((d.pow 2).mul_const Q)).fun_add ((d.pow 3).mul_const K))
  apply E.unique
  apply D.congr_deriv
  simp [L,C,M,Q,K]
  ring

theorem shift_velocity (κ e μ : ℝ) {a : CanonicalPoint} (ha : a ∈ homogeneousChart) (i : Axis) :
    shift (reducedVelocity κ e μ a).1.2 i = -tangentialConstraint e a i := by
  have h := gauge_gradient κ e μ ha 0 (Pi.single i 1)
  simp only [mul_zero,zero_add,zero_mul,Pi.single_apply,ite_mul,mul_ite,
    Finset.sum_ite_eq',Finset.mem_univ,if_true,mul_one,one_mul] at h
  linarith

theorem lapse_velocity (κ e μ : ℝ) {a : CanonicalPoint} (ha : a ∈ homogeneousChart) :
    N (reducedVelocity κ e μ a).1.2 = -(homogeneousNormalConstraint κ e μ a +
      2*N a.1.1*lapseQuadratic κ a + 3*(N a.1.1)^2*lapseCubic κ a) := by
  have h := gauge_gradient κ e μ ha 1 0
  simpa using congrArg Neg.neg h

#print axioms gauge_gradient


/-- Initial primary momenta, homogeneous ADM scalar constraint and Gauss neutrality.
The three momentum constraints follow directly from the charge. -/
structure HomogeneousConstraints (κ e μ : ℝ) (a : CanonicalPoint) : Prop where
  lapse : N a.1.2 = 0
  shift : ∀ i, Physical.shift a.1.2 i = 0
  normal : homogeneousNormalConstraint κ e μ a = 0
  neutral : scalarCharge a = 0

theorem HomogeneousConstraints.tangential {κ e μ : ℝ} {a : CanonicalPoint}
    (h : HomogeneousConstraints κ e μ a) (i : Axis) : tangentialConstraint e a i = 0 := by
  simp [tangentialConstraint,h.neutral]

theorem HomogeneousConstraints.energy {κ e μ : ℝ} {a : CanonicalPoint}
    (h : HomogeneousConstraints κ e μ a) : homogeneousH κ e μ a = 0 := by
  simp [homogeneousH_polynomial,gaugePolynomial,h.normal,h.tangential,lapseQuadratic,
    lapseCubic,h.lapse,h.shift]

def lapseCoefficient (κ : ℝ) (a : CanonicalPoint) : ℝ :=
  N a.1.1*(κ/(2*vol a.1.1))*tr a.1.1 a.1.2 -
    2*(N a.1.1)^2*(κ/(8*vol a.1.1))*N a.1.2

private theorem lapse_on_level (κ e μ : ℝ) {a : CanonicalPoint} (ha : a ∈ homogeneousChart)
    (H : homogeneousH κ e μ a = 0) (Q : scalarCharge a = 0) (b : ∀ i, shift a.1.2 i = 0) :
    N (reducedVelocity κ e μ a).1.2 = lapseCoefficient κ a * N a.1.2 := by
  rw [homogeneousH_polynomial] at H
  simp only [gaugePolynomial,tangentialConstraint,Q,mul_zero,Finset.sum_const_zero,add_zero] at H
  have E : homogeneousNormalConstraint κ e μ a + N a.1.1*lapseQuadratic κ a + (N a.1.1)^2*lapseCubic κ a = 0 := by
    apply (mul_eq_zero.mp (show N a.1.1 * _ = 0 by linear_combination H)).resolve_left ha.2.ne'
  rw [lapse_velocity κ e μ ha]
  simp only [lapseCubic,b,mul_zero,Finset.sum_const_zero,sub_zero] at E ⊢
  unfold lapseQuadratic lapseCoefficient at *
  linear_combination -E

private theorem scalar_momentum_deriv (i : Fin 10) {v : ℝ → CanonicalPoint} {F : CanonicalPoint}
    {t : ℝ} (D : HasDerivAt v F t) :
    HasDerivAt (fun s => (v s).1.2 i) (F.1.2 i) t := by
  let L : CanonicalPoint →L[ℝ] V × V := ContinuousLinearMap.fst ℝ _ _
  let M : (V × V) →L[ℝ] V := ContinuousLinearMap.snd ℝ _ _
  exact ((EuclideanSpace.proj i : V →L[ℝ] ℝ).comp (M.comp L)).hasFDerivAt.comp_hasDerivAt t D

private theorem coefficient_continuous (κ : ℝ) {a : CanonicalPoint} (ha : a ∈ homogeneousChart) :
    ContinuousAt (lapseCoefficient κ) a := by
  have X : ContDiffAt ℝ ∞ (fun w : CanonicalPoint => w.1.1) a := contDiffAt_fst.fst
  have P : ContDiffAt ℝ ∞ (fun w : CanonicalPoint => w.1.2) a := contDiffAt_fst.snd
  have trc : ContinuousAt (fun w : CanonicalPoint => tr w.1.1 w.1.2) a := by
    unfold tr mix
    exact (ContDiffAt.sum (fun i _ => ContDiffAt.sum (fun j _ =>
      (cd_q X i j).mul (cd_q P j i)))).continuousAt
  have vn : vol a.1.1 ≠ 0 := (Real.sqrt_pos.mpr ha.1).ne'
  have volC := (cd_vol X ha.1).continuousAt
  have L := (cd_N X).continuousAt
  have p := (cd_N P).continuousAt
  unfold lapseCoefficient
  fun_prop (disch := first | positivity | exact vn)

/-- The homogeneous Hamiltonian flow propagates the lapse/shift primary
momenta, the normal and tangential secondary constraints, and Gauss neutrality. -/
theorem homogeneous_constraints_propagate (κ e μ τ : ℝ) (hτ : 0 ≤ τ) (v : ℝ → CanonicalPoint)
    (hm : ∀ t ∈ Icc 0 τ, v t ∈ homogeneousChart)
    (ode : ∀ t ∈ Icc 0 τ, HasDerivAt v (reducedVelocity κ e μ (v t)) t)
    (init : HomogeneousConstraints κ e μ (v 0)) :
    ∀ t ∈ Icc 0 τ, HomogeneousConstraints κ e μ (v t) := by
  have E := homogeneous_energy_conserved κ e μ τ v hm ode
  have Q := homogeneous_charge_conserved κ e μ τ v hm ode
  rw [init.energy] at E
  rw [init.neutral] at Q
  have D (i : Axis) (t : ℝ) (ht : t ∈ Icc 0 τ) :
      HasDerivAt (fun s => shift (v s).1.2 i) 0 t := by
    have d := scalar_momentum_deriv (⟨i.val + 7,by omega⟩ : Fin 10) (ode t ht)
    change HasDerivAt (fun s => shift (v s).1.2 i) (shift (reducedVelocity κ e μ (v t)).1.2 i) t at d
    simpa only [shift_velocity κ e μ (hm t ht),tangentialConstraint,Q t ht,mul_zero,neg_zero] using d
  have b (i : Axis) (t : ℝ) (ht : t ∈ Icc 0 τ) : shift (v t).1.2 i = 0 := by
    rw [← init.shift i]
    exact constant_of_has_deriv_right_zero (fun s hs => (D i s hs).continuousAt.continuousWithinAt)
      (fun s hs => (D i s (Ico_subset_Icc_self hs)).hasDerivWithinAt) t ht
  let P := fun t => N (v t).1.2
  let c := fun t => lapseCoefficient κ (v t)
  have DP (t : ℝ) (ht : t ∈ Icc 0 τ) : HasDerivAt P (c t * P t) t := by
    have d := scalar_momentum_deriv 6 (ode t ht)
    change HasDerivAt P (N (reducedVelocity κ e μ (v t)).1.2) t at d
    simpa only [lapse_on_level κ e μ (hm t ht) (E t ht) (Q t ht) (fun i => b i t ht)] using d
  have cC : ContinuousOn (fun t => ‖c t‖) (Icc 0 τ) := by
    intro t ht
    exact ((coefficient_continuous κ (hm t ht)).comp (ode t ht).continuousAt).norm.continuousWithinAt
  obtain ⟨s,_,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0,le_rfl,hτ⟩ cC
  have L : ∀ t ∈ Icc 0 τ, P t = 0 :=
    eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := ‖c s‖)
      (fun t ht => (DP t ht).continuousAt.continuousWithinAt)
      (fun t ht => (DP t (Ico_subset_Icc_self ht)).hasDerivWithinAt) init.lapse
      (fun t ht => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hmax (Ico_subset_Icc_self ht)) (norm_nonneg _))
  intro t ht
  have H := E t ht
  have P0 : N (v t).1.2 = 0 := L t ht
  simp only [homogeneousH_polynomial,gaugePolynomial,tangentialConstraint,Q t ht,P0,lapseQuadratic,
    lapseCubic,fun i => b i t ht,mul_zero,Finset.sum_const_zero,zero_pow (by decide : 2 ≠ 0),
    sub_zero,add_zero] at H
  exact ⟨P0,fun i => b i t ht,(mul_eq_zero.mp H).resolve_left (hm t ht).2.ne',Q t ht⟩

#print axioms homogeneous_constraints_propagate


/-- Initial homogeneous ADM and Gauss constraints construct a local gauge-fixed
Hamiltonian development with propagated constraints and lattice convergence. -/
theorem homogeneous_constrained_development (κ e μ : ℝ) (hκ : κ ≠ 0) (he : e ≠ 0)
    (a : CanonicalPoint) (ha : a.1.1 ∈ admissibleConfigs) (hdata : HomogeneousConstraints κ e μ a) :
    ∃ τ > 0, ∃ v : ℝ → CanonicalPoint, v 0 = a ∧ ContDiff ℝ ∞ v ∧
      RegularFields (homogeneous v) ∧ PeriodicFields (homogeneous v) ∧
      VariationalLaw κ e μ τ (homogeneous v) ∧
      (∀ t ∈ Icc 0 τ, HomogeneousConstraints κ e μ (v t) ∧ ∀ i, tangentialConstraint e (v t) i = 0) ∧
      (∃ U : Region, PhaseConclusion U κ e μ τ (homogeneous v)) ∧
      ∃ U : Region, ConstrainedConclusion U κ e μ τ (homogeneous v) := by
  obtain ⟨τ,hτ,v,h0,hv,hf,hp,law,_,ode,ph,con⟩ := homogeneous_cauchy_limit κ e μ hκ he a ha
  have hm (t : ℝ) (_ : t ∈ Icc 0 τ) : v t ∈ homogeneousChart :=
    ⟨hf.det (t,0),hf.lapse (t,0)⟩
  have prop := homogeneous_constraints_propagate κ e μ τ hτ.le v hm ode (h0 ▸ hdata)
  exact ⟨τ,hτ,v,h0,hv,hf,hp,law,fun t ht => ⟨prop t ht,(prop t ht).tangential⟩,ph,con hdata.neutral⟩

#print axioms homogeneous_constrained_development

end EMKG.Full.Geometry
