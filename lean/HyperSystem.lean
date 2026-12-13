import HyperState
import HyperCurls

/-! Exact symmetric first-order form of the Hamilton equations on
compatible Gauss fields. The definition of the right-hand side applies
to independent states as well as jets coming from a field. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Hyper
open Physical Finset Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {κ e μ : ℝ} {X : V}


variable {f : Fields}

def correction (e : ℝ) (s : State) : Matter :=
  mDefect s.1.1 (twist e s) (-(e * charge s.2.2.1 s.1.2.1))

def source (κ e μ : ℝ) (s : State) : State :=
  let j := embed e s.1 s.2
  push e j (jetFlux κ e μ j) 0 +
    (0, spatial (lowerFlux κ s) + (0,correction e s))

def operator (κ : ℝ) (X : V) (D : Axis → State) : State :=
  (0, back κ X (principal X (fun i => lift κ X (D i).2)))

def rhs (κ e μ : ℝ) (s : State) (D : Axis → State) :=
  source κ e μ s + operator κ s.1.1 D

def System (κ e μ T : ℝ) (v : SpaceTime → State) : Prop :=
  ∀ t ∈ Set.Icc 0 T, ∀ x : Spatial, dt v (t,x) = rhs κ e μ (v (t,x)) (spatialD v (t,x))

theorem reduce_actual (hk : κ ≠ 0) (hf : RegularFields f) {z : SpaceTime}
    (hq : (q (f.X z)).PosDef) (G : continuumGauss e f z = 0) :
    spatial (fun i => action κ (f.X z) (fastGradient (vars e f) z i)) =
      (0,correction e (vars e f z)) + (operator κ (f.X z) (spatialD (vars e f) z)).2 := by
  let D := fastGradient (vars e f) z
  let X := f.X z
  have hn := hf.lapse z
  have H := reduction hk hq hn D (gravity_curl e hf z) (magnetic_curl e hf z)
  have U : mDefect X (curlW (fun i => (D i).2)) (divE (fun i => (D i).2)) =
      correction e (vars e f z) := by
    change mDefect X (curlW (mGrad e f z)) (divE (mGrad e f z)) = _
    rw [scalar_curl e hf,electric_div hf G]
    rfl
  have L (w : Fast) : lift κ X (back κ X w) = w := Prod.ext (lift_back hk hq hn w.1) rfl
  have Z (m : Matter) : lift κ X (0,m) = (0,m) := by
    simp [lift,liftG,Repair.JetVariation.reduced]
  apply (lift_bijective hk hq hn).1
  change lift κ X (spatial _) = lift _ _ ((0,_) + back κ X _)
  rw [lift_add,Z,L,add_comm]
  exact H.trans (congrArg (_ + ·) (congrArg (fun m => ((0,m) : Fast)) U))

theorem rhs_actual (hk : κ ≠ 0) (μ : ℝ) (hf : RegularFields f) {z : SpaceTime}
    (hq : (q (f.X z)).PosDef) (G : continuumGauss e f z = 0) :
    push e (fieldJet f z) (continuumFlux κ e μ f z) (spatialD (continuumFlux κ e μ f) z) =
    rhs κ e μ (vars e f z) (spatialD (vars e f) z) := by
  let s := vars e f z
  have E : embed e s.1 s.2 = fieldJet f z := embed_actual e f z
  have H := push_split e s.1 s.2 (continuumFlux κ e μ f z) (spatialD (continuumFlux κ e μ f) z)
  rw [E] at H
  have P : (fun i => takeFast (spatialD (continuumFlux κ e μ f) z i)) =
      lowerFlux κ s + (fun i => action κ (f.X z) (fastGradient (vars e f) z i)) :=
    funext (flux_gradient κ e μ hf z)
  rw [H,P,spatial_add,reduce_actual hk hf hq G]
  change _ = rhs κ e μ s _
  simp only [rhs,source,E,add_assoc]
  have A (a b : Fast) : ((0,a+b) : State) = (0,a) + (0,b) :=
    Prod.ext (zero_add _).symm rfl
  simp only [A,add_assoc]
  rfl

theorem system_iff (hk : κ ≠ 0) (μ T : ℝ) (hf : RegularFields f) (hp : PeriodicFields f)
    (hq : ∀ t ∈ Set.Icc 0 T, ∀ x, (q (f.X (t,x))).PosDef)
    (G : ∀ t ∈ Set.Icc 0 T, ∀ x, continuumGauss e f (t,x) = 0) :
    VariationalLaw κ e μ T f ↔ System κ e μ T (vars e f) := by
  rw [vars_iff κ e μ T hf hp,System]
  exact forall_congr' fun t => forall_congr' fun ht => forall_congr' fun x =>
    eq_iff_eq_cancel_left.mpr (rhs_actual hk μ hf (hq t ht x) (G t ht x))

theorem system_symbol (κ e μ : ℝ) (s : State) (ξ : Spatial) (v : State) :
    rhs κ e μ s (fun i => ξ i • v) = source κ e μ s + matrix κ s.1.1 ξ v := by
  simp only [rhs,operator,Prod.smul_snd,lift_smul,principal_rank,matrix]

#print axioms system_iff
#print axioms system_symbol
end EMKG.Full.Geometry.Charged.Jets.Hyper
