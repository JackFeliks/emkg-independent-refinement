import TimeJetRateBase
import TimeJetRegular
import GaussLimit

/-! The Hamilton vector field annihilates the continuum Gauss differential
at every smooth admissible periodic field, without a solution hypothesis.
Translate the point under study to the origin and realize the Hamilton vector
as the velocity of an affine germ. Only the singleton time slab is used. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Set Filter Physical
open scoped Real ContDiff Topology
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

private theorem translated_spatial {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f g : SpaceTime → V} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {t : ℝ} {a : Spatial} (eq : ∀ x, f (0,x) = g (t,a+x)) (x : Spatial) (i : Axis) :
    spatialD f (0,x) i = spatialD g (t,a+x) i := by
  apply (Gowdy.line_derivative hf (0,x) (direction i)).unique
  have H : (fun r : ℝ => f ((0,x)+r • direction i)) =
      (fun r : ℝ => g ((t,a+x)+r • direction i)) := by
    funext r
    simp [direction,Prod.mk_add_mk,eq,add_assoc]
  rw [H]
  exact Gowdy.line_derivative hg (t,a+x) (direction i)

private theorem translated_flow (κ e μ : ℝ) {b d : Fields}
    (hb : RegularFields b) (hd : RegularFields d) {t : ℝ} {a : Spatial}
    (eq : ∀ x, fieldValue b (0,x) = fieldValue d (t,a+x)) (x : Spatial) :
    flow κ e μ b (0,x) = flow κ e μ d (t,a+x) := by
  have X (y) := congrArg (fun u => u.1.1) (eq y)
  have P (y) := congrArg (fun u => u.1.2) (eq y)
  have A (i : Axis) (y) := congrArg (fun u => u.2.1.1 i) (eq y)
  have E (i : Axis) (y) := congrArg (fun u => u.2.2.1 i) (eq y)
  have F (y) := congrArg (fun u => u.2.1.2) (eq y)
  have M (y) := congrArg (fun u => u.2.2.2) (eq y)
  simp only [fieldValue] at X P A E F M
  have C (y : Spatial) : continuumFlux κ e μ b (0,y) = continuumFlux κ e μ d (t,a+y) := by
    have dX := funext (translated_spatial hb.X hd.X X y)
    have dF := funext (translated_spatial hb.φ hd.φ F y)
    have dA (i : Axis) := funext (translated_spatial (hb.A i) (hd.A i) (A i) y)
    simp only [continuumFlux,fieldJet,X y,P y,F y,M y,fun i => A i y,fun i => E i y,dX,dF,dA]
  have H := translated_spatial (continuumFlux_smooth κ e μ b hb)
    (continuumFlux_smooth κ e μ d hd) C x
  simp only [flow,euler,C x,H]

private theorem translated_germ (κ e μ : ℝ) {b : Fields}
    (hb : RegularFields b) (hp : PeriodicFields b) (ha : ∀ z, b.X z ∈ admissibleConfigs)
    (t : ℝ) (a : Spatial) :
    ∃ g : Fields, RegularFields g ∧ PeriodicFields g ∧
      (∀ x, fieldValue g (0,x) = fieldValue b (t,a+x)) ∧
      (∀ x, timeField g (0,x) = flow κ e μ b (t,a+x)) := by
  let v := fun z : SpaceTime =>
    fieldValue b (t,a+z.2) + z.1 • flow κ e μ b (t,a+z.2)
  have A : ContDiff ℝ ∞ (fun z : SpaceTime => (t,a+z.2)) :=
    contDiff_const.prodMk (contDiff_const.add contDiff_snd)
  have S : ContDiff ℝ ∞ v :=
    ((field_smooth hb).comp A).add (contDiff_fst.smul ((flow_smooth κ e μ hb).comp A))
  have p : FieldPeriodic (flow κ e μ b) :=
    euler_periodic (continuumFlux_smooth κ e μ b hb) (continuumFlux_periodic κ e μ b hb hp)
  have P : FieldPeriodic v := by
    intro s x y h
    have H (j : Axis) : ∃ k : ℤ, (a+x) j = (a+y) j + (k:ℝ)*(2*π) := by
      obtain ⟨k,hk⟩ := h j
      exact ⟨k,by simp only [Pi.add_apply,hk,add_assoc]⟩
    simp only [v,field_periodic hp t _ _ H,p t _ _ H]
  have V (x : Spatial) : v (0,x) = fieldValue b (t,a+x) := by
    simp only [v,zero_smul,add_zero]
  have C (x : Spatial) : (v (0,x)).1.1 ∈ admissibleConfigs := by
    rw [V x]
    exact ha _
  obtain ⟨g,hg,pg,_,G⟩ := regularize_germ v S P C
  refine ⟨g,hg,pg,fun x => (G.self_of_nhds x).trans (V x),?_⟩
  intro x
  have D : HasDerivAt (fun s : ℝ => v (s,x)) (flow κ e μ b (t,a+x)) 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const
      (flow κ e μ b (t,a+x))).const_add (fieldValue b (t,a+x)))
  have eq : (fun s : ℝ => fieldValue g (s,x)) =ᶠ[𝓝 0] fun s => v (s,x) :=
    G.mono fun _ h => h x
  exact (field_value_derivative hg x 0).unique (D.congr_of_eventuallyEq eq)

private theorem translated_rate (e : ℝ) {u v w q : SpaceTime → CanonicalPoint}
    (hv : ContDiff ℝ ∞ v) (hq : ContDiff ℝ ∞ q) {t : ℝ} {a : Spatial}
    (U : ∀ x, u (0,x) = w (t,a+x)) (V : ∀ x, v (0,x) = q (t,a+x)) (x : Spatial) :
    rate e u v (0,x) = rate e w q (t,a+x) := by
  have D (i : Axis) := translated_spatial (contDiff_pi.mp hv.snd.snd.fst i)
    (contDiff_pi.mp hq.snd.snd.fst i) (fun y => congrArg (fun z => z.2.2.1 i) (V y)) x i
  simp only [rate,D,U x,V x]

theorem rate_flow_zero (κ e μ : ℝ) (he : e≠0) {b : Fields} (hb : RegularFields b)
    (hp : PeriodicFields b) (ha : ∀ z, b.X z ∈ admissibleConfigs) :
    rate e (fieldValue b) (flow κ e μ b) = 0 := by
  funext z
  obtain ⟨t,a⟩ := z
  obtain ⟨g,hg,pg,U,V⟩ := translated_germ κ e μ hb hp ha t a
  have L : ContinuumLaw κ e μ 0 g := by
    intro s hs x
    obtain rfl : s = 0 := le_antisymm hs.2 hs.1
    exact (V x).trans (translated_flow κ e μ hg hb U x).symm
  have O : (0 : Spatial) ∈ cube := by
    refine ⟨le_rfl,?_⟩
    intro i
    change (0:ℝ) ≤ 2*π
    positivity
  have H : rate e (fieldValue g) (timeField g) (0,0) = 0 :=
    gauss_rate_zero κ e μ 0 he g hg pg L 0 ⟨le_rfl,le_rfl⟩ 0 O
  rw [translated_rate e (timeField_smooth g hg) (flow_smooth κ e μ hb) U V 0,add_zero] at H
  exact H

#print axioms rate_flow_zero
end EMKG.Full.Geometry.Charged.Jets
