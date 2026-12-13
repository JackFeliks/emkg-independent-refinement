import HyperTransport
import WaveEnergyTools

/-! Compact control of the signed production term in the transport energy. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Hyper
open Physical Finset Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {κ e μ : ℝ} {X : V}


variable {v : SpaceTime → State} {T : ℝ}

namespace YTransport

def form (w : Grad) := ∑ i, ⟪w i, w i⟫

def rate (κ : ℝ) (v : SpaceTime → State) (z : SpaceTime) (w : Grad) :=
  (∑ i, 2 * ⟪w i, reaction κ v z w i⟫) -
    ∑ j, dx (speedB v j) j z * form w

theorem form_nn (w : Grad) : 0 ≤ form w :=
  sum_nonneg fun _ _ => real_inner_self_nonneg

theorem form_zero {w : Grad} (h : form w = 0) : w = 0 := by
  funext i
  exact inner_self_eq_zero.mp
    ((sum_eq_zero_iff_of_nonneg fun _ _ => real_inner_self_nonneg).mp h i (mem_univ i))

theorem form_pos {w : Grad} (h : w ≠ 0) : 0 < form w :=
  lt_of_le_of_ne (form_nn w) (fun d => h (form_zero d.symm))

theorem form_scale (r : ℝ) (w : Grad) : form (r • w) = r^2 * form w := by
  simp only [form,Pi.smul_apply,real_inner_smul_left,real_inner_smul_right,
    Finset.mul_sum,sq,mul_assoc]

theorem reaction_scale (κ : ℝ) (v : SpaceTime → State) (z : SpaceTime) (r : ℝ) (w : Grad)
    (i : Axis) : reaction κ v z (r • w) i = r • reaction κ v z w i := by
  simp only [reaction,Pi.smul_apply,velX_scale,smul_add,smul_sum]
  exact congrArg (_ + ·) (sum_congr rfl fun j _ => smul_comm _ _ _)

theorem rate_scale (κ : ℝ) (v : SpaceTime → State) (z : SpaceTime) (r : ℝ) (w : Grad) :
    rate κ v z (r • w) = r^2 * rate κ v z w := by
  simp only [rate,Pi.smul_apply,reaction_scale,form_scale,real_inner_smul_left,real_inner_smul_right,
    mul_sub,Finset.mul_sum]
  exact congrArg₂ (· - ·) (sum_congr rfl fun _ _ => by ring) (sum_congr rfl fun _ _ => by ring)

theorem velX_continuous (κ : ℝ) (hv : ContDiff ℝ ∞ v)
    (hd : ∀ z, 0 < (q (v z).1.1).det) (hn : ∀ z, 0 < N (v z).1.1)
    (i : Axis) : Continuous (fun p : SpaceTime × Grad => velX κ (v p.1) (p.2 i)) := by
  have K : Continuous (fun z => fderiv ℝ (jetFlux κ 0 0) (origin (v z))) := by
    refine continuous_iff_continuousAt.mpr fun z => ?_
    have D : 0 < (q (origin (v z)).1.1).det := by rw [origin_eq]; exact hd z
    have H : 0 < N (origin (v z)).1.1 := by rw [origin_eq]; exact hn z
    exact (((jetFlux_analytic κ 0 0 (j:=origin (v z)) D H).fderiv_right
      (m:=∞) (by simp)).continuousAt.comp (f:=originL ∘ v) (x:=z)
        (originL.continuous.comp hv.continuous).continuousAt)
  have L : Continuous (fun p : SpaceTime × Grad => fixedL (p.2 i)) :=
    fixedL.continuous.comp ((continuous_apply i).comp continuous_snd)
  exact (takeL.continuous.comp ((K.comp continuous_fst).clm_apply L)).fst.fst

theorem rate_continuous (κ : ℝ) (hv : ContDiff ℝ ∞ v)
    (hd : ∀ z, 0 < (q (v z).1.1).det) (hn : ∀ z, 0 < N (v z).1.1) :
    Continuous (fun p : SpaceTime × Grad => rate κ v p.1 p.2) := by
  have K (i : Axis) : Continuous (fun p : SpaceTime × Grad => p.2 i) :=
    (continuous_apply i).comp continuous_snd
  have H (j i : Axis) : Continuous (fun p : SpaceTime × Grad => dx (speedB v j) i p.1) :=
    (smooth_dx (smoothB hv j) i).continuous.comp continuous_fst
  exact (continuous_finsetSum _ fun i _ =>
    continuous_const.mul ((K i).inner (𝕜:=ℝ) ((velX_continuous κ hv hd hn i).add
      (continuous_finsetSum _ fun j _ => (H j i).smul (K j))))).sub
      (continuous_finsetSum _ fun j _ => (H j j).mul
        (continuous_finsetSum _ fun i _ => (K i).inner (𝕜:=ℝ) (K i)))

theorem rate_bound (κ T : ℝ) (hv : ContDiff ℝ ∞ v)
    (hd : ∀ z, 0 < (q (v z).1.1).det) (hn : ∀ z, 0 < N (v z).1.1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc 0 T, ∀ x ∈ cube, ∀ w,
      rate κ v (t,x) w ≤ C * form w :=
  ADM.WaveEnergy.compact_bound (fun _ => form) (rate κ v)
    (by unfold form; fun_prop) (rate_continuous κ hv hd hn)
    (fun _ => form_scale) (rate_scale κ v) (fun _ _ _ _ _ => form_pos)

#print axioms rate_bound
end YTransport
end EMKG.Full.Geometry.Charged.Jets.Hyper
