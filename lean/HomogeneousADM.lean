import InitialDataLift
import HomogeneousConstraints

/-! Initial geometric Cauchy data for the spatially homogeneous Hamilton flow.
The convention is k = (∂ₜg)/(2N) in zero shift. The electric field and scalar
normal derivative in the data are undensitized. -/
noncomputable section
namespace EMKG.Full.Geometry
open Set Physical Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 1800000

structure HomogeneousADMData where
  metric : Mat
  curvature : Mat
  lapse : ℝ
  potential : Spatial
  electric : Spatial
  scalar : Plane
  normalScalar : Plane

def HomogeneousADMData.config (d : HomogeneousADMData) : V := packInitial (d.metric,d.lapse,0)
def HomogeneousADMData.phase (d : HomogeneousADMData) (κ : ℝ) : CanonicalPoint :=
  ((d.config,initialMomentum κ d.config d.curvature),(d.potential,d.scalar),
    (fun i => vol d.config * d.electric i, vol d.config • d.normalScalar))

/-- The spatial scalar curvature and the magnetic field vanish for homogeneous
spatial metric and potential. Charged covariant spatial derivatives persist. -/
def HomogeneousADMData.scalarConstraint (d : HomogeneousADMData) (κ e μ : ℝ) : ℝ :=
  let B := d.curvature * d.metric⁻¹
  let w := fun i => chargedD e (d.potential i) d.scalar 0
  ((B*B).trace - B.trace^2) / κ +
    ((∑ i, ∑ j, d.metric i j * d.electric i * d.electric j) + dot d.normalScalar d.normalScalar) / 2 +
    ((∑ i, ∑ j, d.metric⁻¹ i j * dot (w i) (w j)) + μ ^ 2 * dot d.scalar d.scalar) / 2

theorem HomogeneousADMData.q_config (d : HomogeneousADMData) (hg : d.metric.PosDef) :
    q d.config = d.metric :=
  q_packInitial _ (by simpa only [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial]
    using hg.isHermitian) _ _

theorem HomogeneousADMData.admissible (d : HomogeneousADMData) (hg : d.metric.PosDef)
    (hn : 0 < d.lapse) : d.config ∈ admissibleConfigs := by
  refine ⟨d.q_config hg ▸ hg,hn,?_⟩
  simp [Timelike,HomogeneousADMData.config,sq_pos_of_pos hn]

theorem HomogeneousADMData.normal (d : HomogeneousADMData) (κ e μ : ℝ) (hκ : κ ≠ 0)
    (hg : d.metric.PosDef) (hk : d.curvature.transpose = d.curvature) (hn : 0 < d.lapse) :
    homogeneousNormalConstraint κ e μ (d.phase κ) = vol d.config * d.scalarConstraint κ e μ := by
  let X := d.config
  let P := initialMomentum κ X d.curvature
  have qX : q X = d.metric := d.q_config hg
  have hd : 0 < (q X).det := qX ▸ hg.det_pos
  have hv : vol X ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
  have n : N X ≠ 0 := hn.ne'
  have k := kinetic_admPi κ X P d.curvature hκ hd (initialMomentum_geometric _ _ _ hk)
  unfold kinetic at k
  have kin : κ/vol X * ((∑ i, ∑ j, mix X P i j * mix X P j i)-tr X P^2/2) =
      vol X * (((shape X d.curvature * shape X d.curvature).trace -
        (shape X d.curvature).trace^2)/κ) := by
    apply mul_left_cancel₀ n
    linear_combination k
  have elec : (∑ i, ∑ j, q X i j * (vol X*d.electric i) * (vol X*d.electric j)) =
      (vol X)^2 * (∑ i, ∑ j, d.metric i j * d.electric i * d.electric j) := by
    simp only [qX,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    ring
  have sc : dot (vol X • d.normalScalar) (vol X • d.normalScalar) =
      (vol X)^2 * dot d.normalScalar d.normalScalar := by
    simp [dot,smul_eq_mul]; ring
  change κ/vol X*((∑ i, ∑ j, mix X P i j * mix X P j i)-tr X P^2/2) +
    ((∑ i, ∑ j, q X i j * (vol X*d.electric i) * (vol X*d.electric j)) +
      dot (vol X • d.normalScalar) (vol X • d.normalScalar)) / (2*vol X) +
    vol X / 2 * ((∑ i, ∑ j, inv X i j * dot (chargedD e (d.potential i) d.scalar 0)
      (chargedD e (d.potential j) d.scalar 0)) + μ^2*dot d.scalar d.scalar) = _
  rw [kin,elec,sc]
  simp only [shape,inv,qX,HomogeneousADMData.scalarConstraint]
  change _ = vol X * _
  field_simp

theorem HomogeneousADMData.constraints (d : HomogeneousADMData) (κ e μ : ℝ) (hκ : κ ≠ 0)
    (hg : d.metric.PosDef) (hk : d.curvature.transpose = d.curvature) (hn : 0 < d.lapse)
    (hc : d.scalarConstraint κ e μ = 0) (hG : Repair.Midpoint.charge d.normalScalar d.scalar = 0) :
    HomogeneousConstraints κ e μ (d.phase κ) := by
  have hcharge : scalarCharge (d.phase κ) = vol d.config * Repair.Midpoint.charge d.normalScalar d.scalar := by
    simp [scalarCharge,HomogeneousADMData.phase,Repair.Midpoint.charge,smul_eq_mul]; ring
  refine ⟨rfl,?_,by rw [d.normal κ e μ hκ hg hk hn,hc,mul_zero],by rw [hcharge,hG,mul_zero]⟩
  exact fun i => congrFun (shift_packInitial _ _ _) i

/-- All supplied geometry and the undensitized matter fields are recovered
from the initial canonical point. -/
def HomogeneousADMData.realized (d : HomogeneousADMData) (κ : ℝ) (a : CanonicalPoint) : Prop :=
  let X := a.1.1
  let P := a.1.2
  q X = d.metric ∧ N X = d.lapse ∧ shift X = 0 ∧
  (κ/vol X) • (q X * q P * q X - ((q X*q P).trace/2) • q X) = d.curvature ∧
  a.2.1.1 = d.potential ∧ a.2.1.2 = d.scalar ∧
  (∀ i, a.2.2.1 i / vol X = d.electric i) ∧ (vol X)⁻¹ • a.2.2.2 = d.normalScalar

theorem HomogeneousADMData.phase_realized (d : HomogeneousADMData) (κ : ℝ) (hκ : κ ≠ 0)
    (hg : d.metric.PosDef) (hk : d.curvature.transpose = d.curvature) : d.realized κ (d.phase κ) := by
  have hd : 0 < (q d.config).det := d.q_config hg ▸ hg.det_pos
  have hv : vol d.config ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
  refine ⟨d.q_config hg,rfl,shift_packInitial _ _ _,(data_legendre _ _ _ hk hκ hd).2.2.1,rfl,rfl,?_,?_⟩
  · intro i
    change vol d.config * d.electric i / vol d.config = _
    field_simp
  · exact inv_smul_smul₀ hv _

theorem homogeneous_ADM_development (d : HomogeneousADMData) (κ e μ : ℝ) (hκ : κ ≠ 0) (he : e ≠ 0)
    (hg : d.metric.PosDef) (hk : d.curvature.transpose = d.curvature) (hn : 0 < d.lapse)
    (hc : d.scalarConstraint κ e μ = 0) (hG : Repair.Midpoint.charge d.normalScalar d.scalar = 0) :
    ∃ τ > 0, ∃ v : ℝ → CanonicalPoint, v 0 = d.phase κ ∧ d.realized κ (v 0) ∧ ContDiff ℝ ∞ v ∧
      RegularFields (homogeneous v) ∧ PeriodicFields (homogeneous v) ∧
      VariationalLaw κ e μ τ (homogeneous v) ∧
      (∀ t ∈ Icc 0 τ, HomogeneousConstraints κ e μ (v t) ∧ ∀ i, tangentialConstraint e (v t) i = 0) ∧
      (∃ U : Region, PhaseConclusion U κ e μ τ (homogeneous v)) ∧
      ∃ U : Region, ConstrainedConclusion U κ e μ τ (homogeneous v) := by
  obtain ⟨τ,hτ,v,h0,hv,hf,hp,law,hcon,phase,con⟩ := homogeneous_constrained_development κ e μ
    hκ he (d.phase κ) (d.admissible hg hn) (d.constraints κ e μ hκ hg hk hn hc hG)
  exact ⟨τ,hτ,v,h0,h0 ▸ d.phase_realized κ hκ hg hk,hv,hf,hp,law,hcon,phase,con⟩

#print axioms homogeneous_ADM_development
end EMKG.Full.Geometry
