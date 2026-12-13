import HomogeneousADM
import IsoDifferential

/-! Reconstruction of the electric and scalar normal velocities from the
unrestricted Hamiltonian derivative at homogeneous ADM initial data. -/
noncomputable section
namespace EMKG.Full.Geometry
open Physical Repair.Midpoint Repair.Midpoint.Gauge ScalarVariation
open scoped RealInnerProductSpace ContDiff
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 160000

private def momDirection (B : Spatial) (s : Plane) : CanonicalPoint := ((0,0),0,(B,s))

private def momentumEnergy (d : HomogeneousADMData) (B : Spatial) (s : Plane) : ScalarVariation :=
  let v := vol d.config
  let E := fun i => affine (v*d.electric i) (B i)
  let p := affine (v*d.normalScalar.1) s.1
  let q := affine (v*d.normalScalar.2) s.2
  const (d.lapse/(2*v)) * (sum (fun i => sum (fun j => const (d.metric i j) * E i * E j)) +
    (p*p+q*q))

private theorem momentum_test (d : HomogeneousADMData) (κ e μ : ℝ) (hg : d.metric.PosDef)
    (hn : 0 < d.lapse) (B : Spatial) (s : Plane) :
    let F := reducedVelocity κ e μ (d.phase κ)
    (∑ i, F.2.1.1 i * B i) + dot F.2.1.2 s = (momentumEnergy d B s).slope := by
  let K := homogeneousH κ e μ (d.phase κ) - (momentumEnergy d B s).value
  have H (r : ℝ) : homogeneousH κ e μ (d.phase κ + r • momDirection B s) =
      (const K + momentumEnergy d B s).curve r := by
    have hg' := d.q_config hg
    have z : shift d.config = 0 := shift_packInitial _ _ _
    have n : N d.config = d.lapse := rfl
    simp only [K,homogeneousH_polynomial,gaugePolynomial,homogeneousNormalConstraint,tangentialConstraint,
      lapseQuadratic,lapseCubic,momDirection,HomogeneousADMData.phase,Prod.fst_add,Prod.snd_add,
      Prod.smul_mk,Prod.mk_add_mk,smul_zero,add_zero,z,Pi.zero_apply,
      zero_mul,Finset.sum_const_zero,n,hg',momentumEnergy,curve_add,curve_const,curve_mul,curve_sum,
      curve_affine,value_mul,value_const,value_add,value_sum,value_affine,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,dot,Prod.smul_fst,Prod.smul_snd]
    ring
  have hd : (d.phase κ) ∈ homogeneousChart := ⟨(d.admissible hg hn).1.det_pos,hn⟩
  have T := reducedVelocity_work κ e μ hd (momDirection B s)
  simp only [H] at T
  have E := T.unique (const K + momentumEnergy d B s).tangent
  simpa [pointOmega,momDirection,dot] using E

theorem HomogeneousADMData.initial_scalar_velocity (d : HomogeneousADMData) (κ e μ : ℝ)
    (hg : d.metric.PosDef) (hn : 0 < d.lapse) :
    (reducedVelocity κ e μ (d.phase κ)).2.1.2 = d.lapse • d.normalScalar := by
  have x := momentum_test d κ e μ hg hn 0 (1,0)
  have y := momentum_test d κ e μ hg hn 0 (0,1)
  have volNe : vol d.config ≠ 0 := (Real.sqrt_pos.mpr (d.admissible hg hn).1.det_pos).ne'
  simp [momentumEnergy,dot] at x y
  apply Prod.ext
  · change _ = d.lapse * d.normalScalar.1
    rw [x]
    field_simp
    ring
  · change _ = d.lapse * d.normalScalar.2
    rw [y]
    field_simp
    ring

theorem HomogeneousADMData.initial_electric_velocity (d : HomogeneousADMData) (κ e μ : ℝ)
    (hg : d.metric.PosDef) (hn : 0 < d.lapse) (i : Axis) :
    (reducedVelocity κ e μ (d.phase κ)).2.1.1 i = d.lapse * ∑ j, d.metric i j*d.electric j := by
  have E := momentum_test d κ e μ hg hn (Pi.single i 1) 0
  have volNe : vol d.config ≠ 0 := (Real.sqrt_pos.mpr (d.admissible hg hn).1.det_pos).ne'
  have sy := hg.isHermitian
  have sym (a b : Axis) : d.metric a b = d.metric b a := by
    simpa [Matrix.IsHermitian,Matrix.conjTranspose_apply] using congrFun (congrFun sy b) a
  fin_cases i <;> simp [momentumEnergy,dot,Fin.sum_univ_succ,Pi.single_apply] at E ⊢ <;>
    rw [E] <;> simp only [sym 1 0,sym 2 0,sym 2 1] <;> field_simp <;> ring

#print axioms HomogeneousADMData.initial_scalar_velocity
#print axioms HomogeneousADMData.initial_electric_velocity
end EMKG.Full.Geometry
