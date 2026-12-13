import BracketFlow
noncomputable section
namespace EMKG.Full.Algebra
open Finset Filter Set Physical Relative Repair.Midpoint Repair.Midpoint.Gauge
open scoped RealInnerProductSpace ContDiff Topology Real
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 24576
variable {G : Type} [Fintype G] {T : Shifts G} {h : ℝ}
open Geometry Geometry.Charged Geometry.Charged.Jets Geometry.Charged.Jets.ADM
open Geometry.Gowdy
variable {κ e μ τ : ℝ} {f : Fields} {s : Scalar} {b : Axis → Scalar}
open PreQ Metric ConstraintContact
variable {C : ℝ} {u : ∀ n : ℕ, ℝ → Phase (Grid n)}
variable {n : ℕ} {t : ℝ} {a d : Smear}
variable {F K : Phase (Grid n) → ℝ} {y : Phase (Grid n)} {A B P Q : ℝ}

theorem Good.diff (h : Good e n F y) : DifferentiableAt ℝ F y :=
  h.1.differentiableAt (by simp)

theorem Good.sub (h : Good e n F y) (k : Good e n K y) :
    Good e n (fun z => F z - K z) y :=
  ⟨h.1.sub k.1,h.2.sub k.2 h.diff k.diff⟩

theorem field_sub (h : DifferentiableAt ℝ F y) (k : DifferentiableAt ℝ K y) :
    field raiseOmega (fun z => F z - K z) y =
      field raiseOmega F y - field raiseOmega K y := by
  unfold field
  change raiseOmega (fderiv ℝ (F - K) y) = _
  rw [(h.hasFDerivAt.sub k.hasFDerivAt).fderiv,map_sub]

def Ready (κ e μ : ℝ) (f : Fields) (a : Smear) (n : ℕ) (t : ℝ)
    (y : Phase (Grid n)) (F : Phase (Grid n) → ℝ) (A B : ℝ) : Prop :=
  Good e n F y ∧
  (∀ w, |omega (field raiseOmega F y - proj (speedSample κ e μ (recast a f) n t)) w| ≤
    A * spacing n^2 * √(Fintype.card (Grid n) : ℝ) * W (moves n) (spacing n) w) ∧
  W (moves n) (spacing n) (proj (speedSample κ e μ (recast a f) n t)) ≤
    B * √(Fintype.card (Grid n) : ℝ)

theorem Fit.correct (h : Fit κ e μ f a n t y A B) (k : Good e n K y)
    (p : ∀ w, |omega (field raiseOmega K y) w| ≤
      P * spacing n^2 * √(Fintype.card (Grid n) : ℝ) * W (moves n) (spacing n) w) :
    Ready κ e μ f a n t y (fun z => gen κ e μ a n t z - K z) (A+P) B := by
  obtain ⟨g,R,E,U⟩ := h
  refine ⟨g.sub k,?_,E ▸ U⟩
  intro w
  rw [← E,field_sub g.diff k.diff,sub_right_comm,omega_sub]
  exact (abs_sub _ _).trans ((add_le_add (R w) (p w)).trans_eq (by ring))

theorem measure_change {x y L : ℝ} (n : ℕ)
    (E : |x / (Fintype.card (Grid n) : ℝ) - y / (Fintype.card (Grid n) : ℝ)| ≤ L) :
    |spacing n^3 * x - spacing n^3 * y| ≤ (2*π)^3 * L := by
  have H (w : ℝ) : spacing n^3 * w = (2*π)^3 * (w / (Fintype.card (Grid n) : ℝ)) := by
    have p : 0 < (Fintype.card (Grid n) : ℝ) := by positivity
    rw [← grid_volume n]
    field_simp
  rw [H x,H y,← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < (2*π)^3)]
  exact mul_le_mul_of_nonneg_left E (by positivity)

theorem Ready.compare (h : Ready κ e μ f a n t y F A B)
    (k : Ready κ e μ f d n t y K P Q) (ha : 0 ≤ A) (hp : 0 ≤ P) (hs : spacing n ≤ 1) :
    |spacing n^3 * poisson raiseOmega F K y - spacing n^3 *
      omega (speedSample κ e μ (recast a f) n t) (proj (speedSample κ e μ (recast d f) n t))| ≤
      (2*π)^3 * (A*Q + P*B + 784*A*P) * spacing n^2 := by
  have E := measure_change n (pairing_change (dh n) hs ha hp h.2.1 k.2.1 h.2.2 k.2.2)
  rw [← proj_pair,proj_idem_grid,← poisson_eq] at E
  rw [mul_assoc ((2*π)^3)]
  exact E

#print axioms Ready.compare
end EMKG.Full.Algebra
