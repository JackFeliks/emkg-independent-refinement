import RegScatterCost

/-! Reconstruction of a rectangular finite difference of canonical
velocities from the two oriented cotangent rectangles. -/
noncomputable section
namespace EMKG.Full.Selector.Stencil
open Relative Length
open Repair.Midpoint.Gauge (Shifts)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
variable {G : Type} [Fintype G] {T : Shifts G} {U : Region}
variable {h κ e μ : ℝ} {w x y z a b c d : Phase G}

private theorem sub4 {E : Type} [AddCommGroup E] (a b c d : E) :
    a - b - c + d = (a - b) - (c - d) := by abel

theorem scatter4 (T : Shifts G) (h : ℝ) (σ : Bool) (a b c d : G → OJet) :
    fromSites (scatter T h σ (fun j => a j - b j - c j + d j)) =
      (fromSites (scatter T h σ a) - fromSites (scatter T h σ b)) -
      (fromSites (scatter T h σ c) - fromSites (scatter T h σ d)) := by
  rw [← scatter_subtraction, ← scatter_subtraction, ← scatter_subtraction]
  exact congrArg (fun g => fromSites (scatter T h σ g)) (funext fun j => sub4 _ _ _ _)

theorem canonical4 (hh : 0 < h) (he : e ≠ 0)
    (hw : Inside T h U w) (hx : Inside T h U x) (hy : Inside T h U y) (hz : Inside T h U z)
    (ha : Canonical (H T h κ e μ) omega w a)
    (hb : Canonical (H T h κ e μ) omega x b)
    (hc : Canonical (H T h κ e μ) omega y c)
    (hd : Canonical (H T h κ e μ) omega z d) :
    let g := fun σ j => siteGrad T h κ e μ σ w j - siteGrad T h κ e μ σ x j -
      siteGrad T h κ e μ σ y j + siteGrad T h κ e μ σ z j
    a - b - c + d = (2 : ℝ)⁻¹ • (fromSites (scatter T h true (g true)) +
      fromSites (scatter T h false (g false))) := by
  dsimp only
  rw [scatter4,scatter4,sub4,
    canonical_scatter T h κ e μ U w a hh.ne' he hw ha,
    canonical_scatter T h κ e μ U x b hh.ne' he hx hb,
    canonical_scatter T h κ e μ U y c hh.ne' he hy hc,
    canonical_scatter T h κ e μ U z d hh.ne' he hz hd,
    ← smul_sub,← smul_sub,← smul_sub,add_sub_add_comm,add_sub_add_comm,add_sub_add_comm]
  rfl

theorem oriented_mass {L : ℝ} {r : Phase G} (hh : 0 < h) (hL : 0 ≤ L)
    (g : Bool → G → OJet) (hg : ∀ σ, Mixed T h L r (g σ))
    (ha : a = (2 : ℝ)⁻¹ • (fromSites (scatter T h true (g true)) +
      fromSites (scatter T h false (g false)))) :
    defectSq T h a ≤ ((180*L)^2 * 7^3) * ∑ i, budget T h r i := by
  apply cost_mass L
  intro i
  rw [ha,map_smul,map_add,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos (by norm_num : (0:ℝ) < 2),
    inv_mul_le_iff₀ (by norm_num : (0:ℝ) < 2),two_mul]
  exact (norm_add_le _ _).trans (add_le_add
    ((hg true).velocity hh hL true i) ((hg false).velocity hh hL false i))

#print axioms canonical4
#print axioms oriented_mass
end EMKG.Full.Selector.Stencil
