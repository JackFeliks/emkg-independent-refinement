import TorusData
import TimeJetObstruction

/-! A charged, nonvacuum initial trace that no static electromagnetic
gauge can make analytic. The obstruction is in the electric momentum itself. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Cauchy
open Set Filter
open scoped ContDiff Topology Real
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 24576
open Physical ADM ADM.Bridge SmoothLimit ConstraintContact
variable {κ e μ T : ℝ} {b f : Fields}

open Repair.Midpoint Repair.Midpoint.Gauge Subsidiary

theorem electric_obstruction (eq : SliceEq f (gluedData.fields κ e μ)) :
    ¬ AnalyticRepresentative e f := by
  rintro ⟨a,h⟩
  have z : (0 : Spatial) ∈ cube := ⟨le_rfl,fun _ => (show (0:ℝ) ≤ 2*π by positivity)⟩
  have H : ContDiffAt ℝ ω (fun x : Spatial => fieldValue (a.act e f) (0,x)) 0 := (h 0 z).contDiffAt
  have E : ContDiffAt ℝ ω (fun x : Spatial => f.E 0 (0,x)) 0 :=
    contDiffAt_pi.mp H.snd.snd.fst 0
  let line : ℝ → Spatial := fun r _ => r
  have L : ContDiffAt ℝ ω line 0 := contDiffAt_pi.mpr fun _ => contDiffAt_id
  have J : (fun r : ℝ => f.E 0 (0,line r)) = gluedData.B :=
    funext fun r => congrArg (fun u => u.2.2.1 0) (eq (line r))
  apply glued_not_analytic
  rw [← J]
  exact (E.comp (f:=line) 0 L).analyticAt

theorem spatial_profiles (d : SpatialData) (hk : κ ≠ 0) (he : e ≠ 0) (μ : ℝ) :
    ∃ (T : ℝ) (f : Fields), Spacetime κ e μ T (d.fields κ e μ) f ∧
      SmoothGrid κ e μ (d.fields κ e μ) f T ∧ ProjectedLimit κ e μ T (d.fields κ e μ) f := by
  have R := d.regular κ e μ
  have C := spatial_gravity_initial d hk he R (fun _ => rfl)
  obtain ⟨T,f,S,V⟩ := zero_shift hk he R (d.periodic κ e μ)
    (fun _ _ => Gowdy.metric_positive 1 1 zero_lt_one zero_lt_one)
    (fun _ _ => Gowdy.shift_config 1 1)
    (fun x => ⟨(C x).1,(C x).2,d.gauss κ e μ he (0,x)⟩)
  exact ⟨T,f,S,V,V.projected (fun _ _ => by simp [SpatialData.fields,dot])⟩

abbrev electricData := gluedData.fields 1 2 1

structure ElectricExample (T : ℝ) (f : Fields) : Prop where
  actual : Spacetime 1 2 1 T electricData f
  grid : SmoothGrid 1 2 1 electricData f T
  projected : ProjectedLimit 1 2 1 T electricData f
  rates : GridRates electricData f T 0
  noBound : ¬ FiniteBound 1 2 1 electricData
  initial : ¬ AnalyticRepresentative 2 electricData
  physical : ¬ AnalyticRepresentative 2 f
  singular : ¬ AnalyticAt ℝ (f.E 0) (0,0)
  charges :
    2 * charge (f.p (0,fun _ => π/4)) (f.φ (0,fun _ => π/4)) < 0 ∧
    0 < 2 * charge (f.p (0,fun _ => π-π/4)) (f.φ (0,fun _ => π-π/4))
  variation : normalMatterEnergy 2 1 f (0,0) < normalMatterEnergy 2 1 f (0,fun _ => π/2)
  energy : ∀ x : Spatial, 1 ≤ normalMatterEnergy 2 1 f (0,x)
  curvature : ∀ x : Spatial,
    einsteinOf (Bridge.metric f) (inverseMetric (Bridge.metric f)) none none (0,x) ≤ -1/2

theorem nonanalytic_electric : ∃ T f, ElectricExample T f := by
  obtain ⟨T,f,S,V,P⟩ := spatial_profiles gluedData one_ne_zero (show (2:ℝ) ≠ 0 by norm_num) 1
  have L := matter_trace 2 1 S.regular (gluedData.regular 1 2 1) S.eq
  have M (x : Spatial) : 1 ≤ normalMatterEnergy 2 1 f (0,x) := by
    rw [(L x).2.1,gluedData.matter_energy]
    simp only [SpatialData.energy,gluedData]
    nlinarith [sq_nonneg (expNegInvGlue (Real.sin (x 0))),
      sq_nonneg (-deriv (fun y => expNegInvGlue (Real.sin y)) (x 0)/2)]
  refine ⟨T,f,S,V,P,(vanishing_grid S.regular S.constraints P).2,no_finite_bound 1 2 1,
    electric_obstruction (κ:=1) (μ:=1) (fun _ => rfl),electric_obstruction S.eq,
    no_analytic_electric S.eq,?_,?_,M,?_⟩
  · rw [(L _).1,(L _).1]
    exact glued_charge
  · rw [(L _).2.1,(L _).2.1]
    exact glued_energy
  intro x
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,S.pos.le⟩
  have A := (variational_iff 1 2 1 f S.regular S.periodic T).mp S.law 0 h0 x
  have D := normal_energy S.regular A
  have X : f.X (0,x) = Gowdy.config 1 1 := congrArg (fun u => u.1.1) (S.eq x)
  have B (i : Axis) : beta f i (0,x) = 0 := by
    unfold beta
    rw [X,Gowdy.shift_config]
    rfl
  simp only [B,zero_mul,Finset.sum_const_zero,sub_zero] at D
  rw [S.covariant.einstein 0 h0 x none none,S.covariant.inverse]
  linarith [M x]

#print axioms electric_obstruction
#print axioms nonanalytic_electric
end EMKG.Full.Geometry.Charged.Jets.Cauchy
