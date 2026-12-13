import Sobolev
import PowerCore

/-! A first order field evaluated at the two filtered inputs. We require
coefficient bounds, not a commutator estimate, a bound on the difference
of the full velocities in H^s, or a decomposition of a paired power. -/
noncomputable section
namespace EMKG.Uniform
open Finset TimeRef
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
variable {ι H Y : Type} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {s : ℕ} {m C L : ℝ}

def weighted (s : ℕ) (x : ι → Freq) (u : ι → H) : Modes ι H :=
  WithLp.toLp 2 (fun i => wt s (x i) • u i)

theorem weighted_sq (s : ℕ) (x : ι → Freq) (u : ι → H) :
    ‖weighted s x u‖^2 = ∑ i, (wt s (x i)*‖u i‖)^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine sum_congr rfl fun i _ => ?_
  change ‖wt s (x i) • u i‖^2 = _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (wt_pos s _)]

abbrev Coeff (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H] :=
  Fin 3 → Freq → H →L[ℝ] H

def Core.diff (p : Core ι H Y s m C L) (a : Fin 3) (v : ι → H) (j : ι) :=
  ((p.x j a : ℤ) : ℝ) • p.R (v j)

theorem Core.diff_le (p : Core ι H Y s m C L) (a : Fin 3) (u : ι → H) (j : ι) :
    ‖p.diff a u j‖ ≤ ‖p.x j‖ * ‖u j‖ := by
  rw [Core.diff,norm_smul,Real.norm_eq_abs,← Int.norm_eq_abs]
  exact mul_le_mul (norm_le_pi_norm _ _) (p.cap _) (norm_nonneg _) (norm_nonneg _)

/-- H^s coordinates of the projected, unfiltered Euler expression before
multiplication by the outer taper. f is the zeroth order term. -/
def Core.field (p : Core ι H Y s m C L) (M : Coeff H) (u f : ι → H) : Modes ι H :=
  (∑ a, multiply s p.x (M a) (p.diff a u)) + weighted s p.x f

structure Stage (p : Core ι H Y s m C L) (z : Modes ι H) where
  u : ι → H
  v : ι → H
  f : ι → H
  g : ι → H
  M : Coeff H
  N : Coeff H
  filtered : weighted s p.x (u-v) = p.J z
  smooth : Size (s+1) p.x (fun j => ‖v j‖) L
  coeff : ∀ a, Budget s p.Ω (fun d => ‖M a d‖) L
  change : ∀ a, Budget s p.Ω (fun d => ‖M a d - N a d‖) (L*‖z‖)
  source : Size s p.x (fun j => ‖f j-g j‖) (L*‖z‖)
  symbol : ∀ a w i, p.P (p.B a (p.E w)) i = ∑ j, M a (p.x i-p.x j) (w j)
  retract : ∀ w, p.P (p.E w) = w

variable {p : Core ι H Y s m C L} {z : Modes ι H}

def Stage.rem (d : Stage p z) : Modes ι H :=
  (∑ a, (commutator s p.x (d.M a) (p.diff a (d.u-d.v)) +
    multiply s p.x (d.M a - d.N a) (p.diff a d.v))) + weighted s p.x (d.f-d.g)

theorem Stage.expand_direction (d : Stage p z) (a : Fin 3) :
    multiply s p.x (d.M a) (p.diff a d.u) - multiply s p.x (d.N a) (p.diff a d.v) =
    p.P (p.B a (p.E (p.D a (p.J z)))) +
      (commutator s p.x (d.M a) (p.diff a (d.u-d.v)) +
      multiply s p.x (d.M a - d.N a) (p.diff a d.v)) := by
  ext i
  simp only [PiLp.sub_apply,PiLp.add_apply,commutator_eq,d.symbol,
    ← d.filtered,p.diag]
  change (∑ j, wt s (p.x i) • d.M a (p.x i-p.x j) (p.diff a d.u j)) -
    (∑ j, wt s (p.x i) • d.N a (p.x i-p.x j) (p.diff a d.v j)) =
    (∑ j, d.M a (p.x i-p.x j) (((p.x j a : ℤ) : ℝ) • p.R (wt s (p.x j) • (d.u j - d.v j)))) +
    (_ + ∑ j, wt s (p.x i) • (d.M a (p.x i-p.x j) - d.N a (p.x i-p.x j)) (p.diff a d.v j))
  rw [smul_sum,← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [Core.diff,Pi.sub_apply,map_sub,map_smul,sub_apply]
  module

theorem Stage.expand (d : Stage p z) :
    p.field d.M d.u d.f - p.field d.N d.v d.g =
      p.P (principalSum p.E p.B p.D (p.J z) + p.E d.rem) := by
  have ff : weighted s p.x (d.f-d.g) = weighted s p.x d.f - weighted s p.x d.g := by
    ext i
    exact smul_sub _ _ _
  rw [map_add,d.retract,principalSum,map_sum,Stage.rem,ff]
  unfold Core.field
  have eq := sum_congr (s₁:=univ) rfl (fun a _ => d.expand_direction a)
  rw [sum_sub_distrib,sum_add_distrib] at eq
  rw [add_sub_add_comm,eq]
  rw [add_assoc]

#print axioms weighted_sq
#print axioms Core.diff_le
#print axioms Stage.expand_direction
#print axioms Stage.expand
end EMKG.Uniform
