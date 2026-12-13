import TimeJetAll
import TimeJetFlat
import ChargedSpatialMagneticWitness
import ChargedSpatialEndpoint

/-! All-order smooth realizations of the electric and magnetic constraint
families. The explicit counterexamples retain the spatial variation of
the original charge, energy, magnetic curvature and matter momentum at
the initial torus. All orders and exact Gauss alone do not ensure a
positive-time variational law. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Physical Repair.Midpoint Real
open scoped Real ContDiff
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

private theorem unit_admissible (h : 0 < N (Gowdy.config 1 1)) :
    Gowdy.config 1 1 ∈ admissibleConfigs :=
  ⟨Gowdy.metric_positive 1 1 zero_lt_one zero_lt_one,h,by simp [Timelike]⟩

theorem spatial_all (d : SpatialData) {κ e μ : ℝ} (hk : κ ≠ 0) (he : e≠0) :
    ChargedSlice κ e μ d ∧
    ∃ f : Fields, (∀ n : ℕ, Approx κ e μ (d.fields κ e μ) n f) ∧
      (∀ z, continuumGauss e f z = 0) := by
  have H := d.regular κ e μ
  exact ⟨charged_slice d hk he,all_orders_gauss κ e μ he _ H (d.periodic κ e μ)
    (fun x => unit_admissible (H.lapse (0,x)))
    (fun _ => by change (1:ℝ)/2 < 1; norm_num)
    (fun x => d.gauss κ e μ he (0,x))⟩

theorem magnetic_all (d : MagneticData) {κ e μ : ℝ} (hk : κ ≠ 0) (he : e≠0) :
    MagneticSlice d κ e μ ∧
    ∃ f : Fields, (∀ n : ℕ, Approx κ e μ (d.fields κ e μ) n f) ∧
      (∀ z, continuumGauss e f z = 0) := by
  have H := magnetic_slice d κ e μ hk he
  exact ⟨H,all_orders_gauss κ e μ he _ H.regular H.periodic
    (fun x => unit_admissible (H.regular.lapse (0,x)))
    (fun _ => by change (1:ℝ)/2 < 1; norm_num)
    (fun x => H.gauss (0,x))⟩

theorem spatial_counterexample (d : SpatialData) {κ e μ : ℝ} (hk : κ ≠ 0) (he : e≠0) :
    ChargedSlice κ e μ d ∧
    ∃ f : Fields, (∀ n : ℕ, Approx κ e μ (d.fields κ e μ) n f) ∧
      (∀ z, continuumGauss e f z = 0) ∧ ∀ T > 0, ¬ VariationalLaw κ e μ T f := by
  obtain ⟨H,_,h,hG⟩ := spatial_all (μ:=μ) d hk he
  exact ⟨H,flat_counterexample h hG rfl⟩

theorem magnetic_counterexample (d : MagneticData) {κ e μ : ℝ} (hk : κ ≠ 0) (he : e≠0) :
    MagneticSlice d κ e μ ∧
    ∃ f : Fields, (∀ n : ℕ, Approx κ e μ (d.fields κ e μ) n f) ∧
      (∀ z, continuumGauss e f z = 0) ∧ ∀ T > 0, ¬ VariationalLaw κ e μ T f := by
  obtain ⟨H,_,h,hG⟩ := magnetic_all (μ:=μ) d hk he
  exact ⟨H,flat_counterexample h hG rfl⟩

theorem matter_trace (e μ : ℝ) {f b : Fields} (hf : RegularFields f) (hb : RegularFields b)
    (eq : SliceEq f b) (x : Spatial) :
    charge (f.p (0,x)) (f.φ (0,x)) = charge (b.p (0,x)) (b.φ (0,x)) ∧
    normalMatterEnergy e μ f (0,x) = normalMatterEnergy e μ b (0,x) ∧
    xyMagnetic f (0,x) = xyMagnetic b (0,x) ∧
    ∀ i, matterMomentum e f i (0,x) = matterMomentum e b i (0,x) := by
  have X : f.X (0,x) = b.X (0,x) := congrArg (fun u => u.1.1) (eq x)
  have A (i : Axis) (y : Spatial) : f.A i (0,y) = b.A i (0,y) :=
    congrArg (fun u => u.2.1.1 i) (eq y)
  have E (i : Axis) : f.E i (0,x) = b.E i (0,x) := congrArg (fun u => u.2.2.1 i) (eq x)
  have F (y : Spatial) : f.φ (0,y) = b.φ (0,y) := congrArg (fun u => u.2.1.2) (eq y)
  have M : f.p (0,x) = b.p (0,x) := congrArg (fun u => u.2.2.2) (eq x)
  have dA (i j : Axis) := spatial_trace (hf.A i) (hb.A i) (A i) x j
  have dF := spatial_trace hf.φ hb.φ F x
  simp only [xyMagnetic,matterMomentum,normalMatterEnergy,X,A,E,F,M,dA,dF]
  exact ⟨trivial,trivial,trivial,fun _ => trivial⟩

theorem sine_counterexample :
    ChargedSlice 1 2 1 sineData ∧
    ∃ f : Fields, (∀ n : ℕ, Approx 1 2 1 (sineData.fields 1 2 1) n f) ∧
      (∀ z, continuumGauss 2 f z = 0) ∧ (∀ T > 0, ¬ VariationalLaw 1 2 1 T f) ∧
      (2 * charge (f.p (0,0)) (f.φ (0,0)) = -1) ∧
      (2 * charge (f.p (0,fun _ => π)) (f.φ (0,fun _ => π)) = 1) ∧
      normalMatterEnergy 2 1 f (0,0) < normalMatterEnergy 2 1 f (0,fun _ => π/2) := by
  obtain ⟨H,f,h,hG,bad⟩ := spatial_counterexample (κ:=1) (e:=2) (μ:=1) sineData
    (by norm_num) (by norm_num)
  refine ⟨H,f,h,hG,bad,?_⟩
  have K := matter_trace 2 1 (h 0).regular (sineData.regular 1 2 1) (h 0).initial
  rw [(K _).1,(K _).1,(K _).2.1,(K _).2.1]
  exact sine_nonuniform 1 1

theorem magnetic_example_counterexample :
    let x : SpaceTime := (0,0)
    let y : SpaceTime := (0,fun _ => π)
    MagneticSlice magneticExample 1 2 1 ∧
    ∃ f : Fields, (∀ n : ℕ, Approx 1 2 1 (magneticExample.fields 1 2 1) n f) ∧
      (∀ z, continuumGauss 2 f z = 0) ∧ (∀ T > 0, ¬ VariationalLaw 1 2 1 T f) ∧
      2 * charge (f.p x) (f.φ x) = -1 ∧ 2 * charge (f.p y) (f.φ y) = 1 ∧
      xyMagnetic f x = 1 ∧ xyMagnetic f y = -1 ∧
      matterMomentum 2 f 1 x = -2 ∧ matterMomentum 2 f 1 y = 2 ∧
      normalMatterEnergy 2 1 f x < normalMatterEnergy 2 1 f (0,fun _ => π/2) := by
  dsimp only
  obtain ⟨H,f,h,hG,bad⟩ := magnetic_counterexample (κ:=1) (e:=2) (μ:=1) magneticExample
    (by norm_num) (by norm_num)
  refine ⟨H,f,h,hG,bad,?_⟩
  have K := matter_trace 2 1 (h 0).regular H.regular (h 0).initial
  rw [(K _).1,(K _).1,(K _).2.2.1,(K _).2.2.1,(K _).2.2.2,(K _).2.2.2,(K _).2.1,(K _).2.1]
  obtain ⟨_,u,v,r,s,p,q,_,_,w⟩ := magnetic_nonuniform
  exact ⟨u,v,r,s,p,q,w⟩

#print axioms spatial_all
#print axioms magnetic_all
#print axioms sine_counterexample
#print axioms magnetic_example_counterexample
end EMKG.Full.Geometry.Charged.Jets
