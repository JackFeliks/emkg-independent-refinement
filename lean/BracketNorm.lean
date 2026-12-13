import TestDuality
import SignedCanonical
import CoupledFlow
noncomputable section
namespace EMKG.Full.Algebra
open Finset Filter Set Physical Relative Repair.Midpoint Repair.Midpoint.Gauge
open scoped RealInnerProductSpace ContDiff Topology Real
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 24576
variable {G : Type} [Fintype G] {T : Shifts G} {h : ℝ}

def site (y : Phase G) (x : G) : CanonicalPoint :=
  ((y.1.1 x,y.1.2 x),(fun i => y.2.1.1 i x,y.2.1.2 x),
    (fun i => y.2.2.1 i x,y.2.2.2 x))

omit [Fintype G] in
theorem site_from (y : G → CanonicalPoint) (x : G) : site (fromSites y) x = y x := rfl
omit [Fintype G] in
theorem from_site (y : Phase G) : fromSites (site y) = y := rfl

def rot (v : CanonicalPoint) : CanonicalPoint := ((-v.1.2,v.1.1),-v.2.2,v.2.1)
def dual (v : Phase G) : Phase G := fromSites (rot ∘ site v)
def raw (v : Phase G) : ℝ := ∑ x, ‖site v x‖^2

theorem rot_norm (v : CanonicalPoint) : ‖rot v‖ = ‖v‖ := by
  simp only [rot,Prod.norm_def,norm_neg]
  rw [max_comm ‖v.1.2‖]
  exact congrArg (max _) (max_comm _ _)

theorem raw_dual (v : Phase G) : raw (dual v) = raw v := by
  simp only [raw,dual,site_from,Function.comp_apply,rot_norm]

private theorem prod_sq {A B : Type} [NormedAddCommGroup A] [NormedAddCommGroup B]
    (w : A × B) : ‖w‖ ^ 2 ≤ ‖w.1‖^2 + ‖w.2‖^2 := by
  rw [Prod.norm_def]
  rcases le_total ‖w.1‖ ‖w.2‖ with a|a
  · rw [max_eq_right a]; exact le_add_of_nonneg_left (sq_nonneg _)
  · rw [max_eq_left a]; exact le_add_of_nonneg_right (sq_nonneg _)

private theorem plane_sq (p : Plane) : ‖p‖^2 ≤ dot p p := by
  simpa only [Real.norm_eq_abs,sq_abs,dot,← sq] using prod_sq p

private theorem space_sq (p : Axis → ℝ) : ‖p‖^2 ≤ ∑ i, p i ^2 := by
  have hn : 0 ≤ ∑ i, p i ^2 := sum_nonneg fun _ _ => sq_nonneg _
  apply (Real.le_sqrt (norm_nonneg _) hn).mp
  apply (pi_norm_le_iff_of_nonempty p).mpr
  intro i
  rw [Real.norm_eq_abs]
  apply Real.abs_le_sqrt
  exact single_le_sum (f:=fun i => p i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)

theorem site_lower (v : CanonicalPoint) : ‖v‖^2 ≤ pointOmega v (rot v) := by
  have F : pointOmega v (rot v) = _ := dualTest_sq (fun _ => v) (0,0)
  rw [F]
  refine (prod_sq v).trans (add_le_add (prod_sq _) ?_)
  exact (prod_sq v.2).trans (by
    linarith only [prod_sq v.2.1,prod_sq v.2.2,space_sq v.2.1.1,space_sq v.2.2.1,
      plane_sq v.2.1.2,plane_sq v.2.2.2])

theorem dual_lower (y : Phase G) : raw y ≤ omega y (dual y) := by
  change _ ≤ omega (fromSites (site y)) (fromSites (rot ∘ site y))
  rw [omega_fromSites]
  exact sum_le_sum fun x _ => site_lower (site y x)

theorem raw_nonneg (y : Phase G) : 0 ≤ raw y := sum_nonneg fun _ _ => sq_nonneg _

theorem omega_sub (a b w : Phase G) : omega (a-b) w = omega a w - omega b w := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ b,omega_add_left,omega_smul_left]
  ring

theorem omega_sub_snd (a b w : Phase G) : omega w (a-b) = omega w a - omega w b := by
  rw [skew,omega_sub,skew a,skew b]; ring

end EMKG.Full.Algebra
