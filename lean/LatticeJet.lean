import MainLimit

/-! Reconstruction identities for both signs of the physical lattice.
Cyclic closure concerns the ordinary curl, before the nonlinear
magnetic readout. -/
noncomputable section
namespace EMKG.Full.PositiveStep
open Set Relative
open Repair.Midpoint (mid Plane)
open Repair.Midpoint.Gauge (Shifts Edges ForwardCommutes turn turnCommutes step edge
  covariant rawCurl magnetic)
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192
namespace Lattice
variable {G : Type} {T : Shifts G} {h k κ e μ : ℝ}

def diff {E : Type} [AddCommGroup E] [Module ℝ E] (T : Shifts G) (h : ℝ)
    (σ : Bool) (i : Fin 3) (f : G → E) (x : G) :=
  (step h σ)⁻¹ • (f (turn T σ i x) - f x)

theorem diff_comm {E : Type} [AddCommGroup E] [Module ℝ E] (hc : ForwardCommutes T)
    (h : ℝ) (σ : Bool) (i j : Fin 3) (f : G → E) (x : G) :
    diff T h σ i (diff T h σ j f) x = diff T h σ j (diff T h σ i f) x := by
  simp only [diff,turnCommutes T hc σ j i]
  module

def Closed (T : Shifts G) (h : ℝ) (σ : Bool) (c : G → MatterLift.Tensor) : Prop :=
  ∀ (i j l : Fin 3) (x : G),
    diff T h σ i (fun v => c v j l) x +
    diff T h σ j (fun v => c v l i) x +
    diff T h σ l (fun v => c v i j) x = 0

theorem raw_closed (hc : ForwardCommutes T) (h : ℝ) (σ : Bool) (a : Edges G) :
    Closed T h σ (fun v i j => rawCurl T h σ a i j v) := by
  intro i j l x
  simp only [diff,smul_eq_mul,rawCurl,turnCommutes T hc σ j i,
    turnCommutes T hc σ l i,turnCommutes T hc σ l j]
  ring

def side (σ : Bool) (z : Jet) : MatterLift.Signed :=
  if σ then z.2.2.2.1 else z.2.2.2.2

def metricDiff (σ : Bool) (z : Jet) (i : Fin 3) :=
  if σ then z.2.1.2.2.1 i + z.2.1.2.2.2 i else z.2.1.2.2.1 i - z.2.1.2.2.2 i

structure Reconstructed (T : Shifts G) (h : ℝ) (y : Phase G) (z : G → Jet) : Prop where
  grav : ∀ x σ i, metricDiff σ (z x) i = diff T h σ i y.1.1 x
  scalar : ∀ x σ i, (side σ (z x)).2.1.2 i = diff T h σ i y.2.1.2 x
  curl : ∀ x σ i j, (side σ (z x)).2.2 i j = rawCurl T h σ y.2.1.1 i j x
  grav_comm : ∀ x σ i j, diff T h σ i (fun v => metricDiff σ (z v) j) x =
    diff T h σ j (fun v => metricDiff σ (z v) i) x
  scalar_comm : ∀ x σ i j, diff T h σ i (fun v => (side σ (z v)).2.1.2 j) x =
    diff T h σ j (fun v => (side σ (z v)).2.1.2 i) x
  curl_closed : ∀ σ, Closed T h σ (fun v => (side σ (z v)).2.2)
  charged : ∀ (e : ℝ) x σ i, let s := side σ (z x)
    MatterLift.scalarReadout e (step h σ) (s.1.1 i) (s.2.1.1 i) (s.2.1.2 i) =
      covariant T h e σ y.2 i x
  field : ∀ (e : ℝ), e ≠ 0 → ∀ x σ i j,
    MatterLift.magneticReadout e (step h σ) ((side σ (z x)).2.2 i j) =
      magnetic T h e σ y.2.1.1 i j x

variable [Fintype G]
def lift (T : Shifts G) (h : ℝ) (y : Phase G) : G → Jet := slots (base h) (J T h) y

theorem side_lift (T : Shifts G) (h : ℝ) (y : Phase G) (x : G) (σ : Bool) :
    side σ (lift T h y x) = MatterLift.signed T h σ x y.2 := by
  rw [lift,slots_eq]
  cases σ <;> rfl

theorem metric_lift (T : Shifts G) (h : ℝ) (y : Phase G) (x : G) (σ : Bool) (i : Fin 3) :
    metricDiff σ (lift T h y x) i = diff T h σ i y.1.1 x := by
  rw [lift,slots_eq]
  cases σ <;> simp only [metricDiff,observeG,LinearMap.coe_mk,AddHom.coe_mk,
    diff,step,turn,Bool.false_eq_true,if_false,if_true,inv_neg,mul_inv_rev] <;> module

theorem reconstructed (hc : ForwardCommutes T) (hh : h ≠ 0) (y : Phase G) :
    Reconstructed T h y (lift T h y) := by
  have ht (σ : Bool) : step h σ ≠ 0 := by cases σ <;> simp [step,hh]
  refine ⟨metric_lift T h y,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x σ i
    rw [side_lift]
    rfl
  · intro x σ i j
    rw [side_lift]
    rfl
  · intro x σ i j
    simp only [metric_lift]
    exact diff_comm hc h σ i j _ x
  · intro x σ i j
    simp only [side_lift]
    exact diff_comm hc h σ i j y.2.1.2 x
  · intro σ
    simp only [side_lift]
    exact raw_closed hc h σ y.2.1.1
  · intro e x σ i
    simp only [side_lift,MatterLift.signed]
    exact MatterLift.scalarReadout_eq _ _ _ _ _ (ht σ)
  · intro e he x σ i j
    rw [side_lift]
    exact MatterLift.magneticReadout_eq _ _ _ (ht σ) he

#print axioms diff_comm
#print axioms raw_closed
#print axioms metric_lift
#print axioms reconstructed
end Lattice
end EMKG.Full.PositiveStep
