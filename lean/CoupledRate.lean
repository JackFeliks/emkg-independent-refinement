import Coercive
import ReferenceLift

/-! No accuracy hypothesis on either evolving subsystem. The only forcing
is the observed residual of the single comparison path for the full H. -/
noncomputable section
namespace EMKG.Full
open Set Relative Repair.JetVariation Repair.Wave
open Repair.Midpoint.Gauge (Shifts)
open Physical (coeff wave q)
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 100000

variable {G : Type} [Fintype G] (T : Shifts G) (h κ e μ : ℝ)
  (u v : ℝ → Phase G)

/-- This condition depends on the reference alone. The comparison velocity
d is its actual tangent. The vector b is prescribed by Hamilton's equations
at the same state and need not equal d. M is an unnormalized squared budget. -/
def Consistent (L M t : ℝ) : Prop :=
  ReferenceBounds T (2*h)⁻¹ (readout T h κ v t) L ∧
  ∃ d b : Phase G, HasDerivAt v d t ∧ Canonical (H T h κ e μ) omega (v t) b ∧
    (∀ x, ‖J T h x d‖ ≤ L) ∧ defectSq T h (d-b) ≤ M

private theorem close_drive {R S F M B P Q D K W p q r : ℝ}
    (hB : 0 ≤ B) (hP : 0 ≤ P) (hD : 0 ≤ D) (hK : 0 ≤ K) (hW : 0 ≤ W)
    (hF : 0 ≤ F) (hM : 0 ≤ M) (hR : R ≤ B*F) (hS : S ≤ P*M)
    (hp : p ≤ Q*(F+M)) (hq : q ≤ D*(R+S)) {A : ℝ} (hr : r ≤ A*(F+M)) :
    p + K*q + W*r ≤ (Q + K*D*(B+P) + W*A)*(F+M) := by
  have hg : R+S ≤ (B+P)*(F+M) := by
    linarith only [hR,hS,mul_nonneg hB hM,mul_nonneg hP hF]
  have hu := hq.trans (mul_le_mul_of_nonneg_left hg hD)
  exact (add_le_add (add_le_add hp (mul_le_mul_of_nonneg_left hu hK))
    (mul_le_mul_of_nonneg_left hr hW)).trans (le_of_eq (by ring))

theorem coupled_differential (U : Region) (κ e μ L K W : ℝ) (hK : 0 ≤ K) (hW : 0 ≤ W)
    (hp : ∀ X ∈ U.chart, (q X).PosDef)
    (symbols : ∀ X ∈ U.chart, Match (coeff κ) (wave κ) X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {G : Type} [Fintype G] (T : Shifts G) (h : ℝ)
      (u v : ℝ → Phase G) (g : ℝ → Fin 10 → State G) (r : ℝ → G → V) (M t : ℝ),
      h ≠ 0 → e ≠ 0 → Commuting T → Comparison T h κ e μ u v g r U L t →
      Consistent T h κ e μ v L M t →
      DifferentiableAt ℝ (coupled T h κ e μ u v K W) t ∧
      deriv (coupled T h κ e μ u v K W) t ≤ C * (defectSq T h (u t-v t) + M) := by
  obtain ⟨B,hB,obs⟩ := size_matter_le U κ
  obtain ⟨P,hP,lift⟩ := reference_lift U κ e μ symbols
  obtain ⟨Q,hQ,mrate⟩ := matter_differential U κ e μ L symbols
  obtain ⟨D,hD,grate⟩ := gravity_differential U κ e μ L hp symbols
  obtain ⟨A,hA,zrate⟩ := position_rate U κ e μ
  refine ⟨Q + K*D*(B+P) + W*A, by positivity, ?_⟩
  intro G _ T h u v g r M t hh he ht cmp ref
  obtain ⟨_,d,b,hd,hb,velocity,defect⟩ := ref
  obtain ⟨a,ha,ca⟩ := cmp.canonical
  have hu := cmp.actual
  have hv := cmp.reference
  have herr := (lift T h v g r L t b d hh he ht hv hd hb cmp.waveLaw cmp.configLaw).trans
    (mul_le_mul_of_nonneg_left defect hP)
  obtain ⟨p,hp',mp⟩ := mrate T h u v t a b d hh he hu hv ha hd ca hb velocity
  obtain ⟨z,hz,zp⟩ := zrate T h u v t a b d hh he hu hv ha hd ca hb
  obtain ⟨hdiff,gr⟩ := grate T h u v g r t hh he ht cmp
  have H : HasDerivAt (coupled T h κ e μ u v K W)
      (p + K * deriv (augmented T h κ u v) t + W*z) t :=
    (hp'.fun_add (hdiff.hasDerivAt.const_mul K)).fun_add (hz.const_mul W)
  refine ⟨H.differentiableAt, ?_⟩
  rw [H.deriv]
  unfold inputSq at gr
  rw [add_assoc (matterSq T h (u t) (v t)), ← add_assoc] at gr
  have hm := (obs_nonneg T h (d-b)).trans defect
  have mp' := mp.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl defect) hQ)
  have zp' := zp.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl defect) hA)
  exact close_drive hB hP hD hK hW (obs_nonneg T h _) hm (obs T h u v t hu hv)
    herr mp' gr zp'

#print axioms coupled_differential
end EMKG.Full
