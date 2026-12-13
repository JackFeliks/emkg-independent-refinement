import ChargedInitialVelocity
import ChargedSpatialCharge
import ChargedInitSpatial
import VariationalLaw

/-! Locality of the Hamilton vector field on a spatial slice.
Equality on a single slice suffices, without equality of time derivatives. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged
open Physical Set
open scoped ContDiff
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

theorem spatial_trace {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f g : SpaceTime → V} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {t : ℝ} (eq : ∀ x, f (t,x) = g (t,x)) (x : Spatial) (i : Axis) :
    spatialD f (t,x) i = spatialD g (t,x) i := by
  apply (Gowdy.line_derivative hf (t,x) (direction i)).unique
  have H : (fun r : ℝ => f ((t,x)+r • direction i)) =
      (fun r : ℝ => g ((t,x)+r • direction i)) := by
    funext r
    simp [direction,Prod.mk_add_mk,eq]
  rw [H]
  exact Gowdy.line_derivative hg (t,x) (direction i)

theorem euler_trace (κ e μ : ℝ) {b d : Fields} (hb : RegularFields b) (hd : RegularFields d)
    {t : ℝ} (eq : ∀ x, fieldValue b (t,x) = fieldValue d (t,x)) (x : Spatial) :
    euler (continuumFlux κ e μ b) (t,x) = euler (continuumFlux κ e μ d) (t,x) := by
  have X (y) := congrArg (fun u => u.1.1) (eq y)
  have P (y) := congrArg (fun u => u.1.2) (eq y)
  have A (i : Axis) (y) := congrArg (fun u => u.2.1.1 i) (eq y)
  have E (i : Axis) (y) := congrArg (fun u => u.2.2.1 i) (eq y)
  have F (y) := congrArg (fun u => u.2.1.2) (eq y)
  have M (y) := congrArg (fun u => u.2.2.2) (eq y)
  simp only [fieldValue] at X P A E F M
  have C (y : Spatial) : continuumFlux κ e μ b (t,y) = continuumFlux κ e μ d (t,y) := by
    have dX := funext (spatial_trace hb.X hd.X X y)
    have dF := funext (spatial_trace hb.φ hd.φ F y)
    have dA (i : Axis) := funext (spatial_trace (hb.A i) (hd.A i) (A i) y)
    simp only [continuumFlux,fieldJet,X y,P y,F y,M y,fun i => A i y,fun i => E i y,dX,dF,dA]
  have D := spatial_trace (continuumFlux_smooth κ e μ b hb) (continuumFlux_smooth κ e μ d hd) C x
  simp only [euler,C x,D]

namespace SpatialData
variable (d : SpatialData) (κ e μ : ℝ)

def velocity := euler (continuumFlux κ e μ (d.fields κ e μ))

theorem velocity_law :
    ContDiff ℝ ∞ (d.velocity κ e μ) ∧ FieldPeriodic (d.velocity κ e μ) ∧
    ∀ u : Fields, ContDiff ℝ ∞ (fieldValue u) → PeriodicFields u →
      HasDerivAt (fun r : ℝ => continuumH κ e μ (perturb (d.fields κ e μ) u r) 0)
        (spatialIntegral (fun z => pointOmega (d.velocity κ e μ z) (fieldValue u z)) 0) 0 := by
  have h := d.regular κ e μ
  have p := d.periodic κ e μ
  have H := continuumFlux_smooth κ e μ _ h
  exact ⟨euler_smooth H,euler_periodic H (continuumFlux_periodic κ e μ _ h p),
    fun u hu hp => continuum_euler_variation κ e μ _ h p u hu hp 0⟩

theorem forced_velocity {T : ℝ} (hT : 0 ≤ T) {b : Fields} (hb : RegularFields b)
    (hp : PeriodicFields b) (law : VariationalLaw κ e μ T b)
    (eq : ∀ x, fieldValue b (0,x) = fieldValue (d.fields κ e μ) (0,x)) (x : Spatial) :
    timeField b (0,x) = d.velocity κ e μ (0,x) :=
  ((variational_iff κ e μ b hb hp T).mp law 0 ⟨le_rfl,hT⟩ x).trans
    (euler_trace κ e μ hb (d.regular κ e μ) eq x)

#print axioms forced_velocity
end SpatialData
end EMKG.Full.Geometry.Charged
