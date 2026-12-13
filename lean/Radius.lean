import Trajectory
import SignedConsistency

/-! Conditional temporal consistency at one EMKG midpoint. The time
parameter is the signed full step. All observations use the same spatial
mesh h. No relation between that mesh and the time step is used here. -/

noncomputable section
namespace EMKG.Full.PositiveStep
open Set Relative Repair.JetVariation
open Repair.Midpoint (mid)
open Repair.Midpoint.Gauge (Shifts)

set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

variable {G : Type} [Fintype G]

/-- z(s) is the comparison sample at the central time plus s/2. For
nonzero s the secant law determines d(s). The path b(s) is canonical at
the paired midpoint, including the zero-radius state. The spatial residual
is required only at radius zero. Constructing these profiles uniformly
from a continuum solution is a separate consistency problem. -/
def RadiusProfile (T : Shifts G) (h κ e μ : ℝ) (u v : Phase G) (k L H0 H1 : ℝ) : Prop :=
  ∃ z d b : ℝ → Phase G,
    z (-k) = u ∧ z k = v ∧
    (∀ s ∈ Icc (-k) k, z s - z (-s) = s • d s) ∧
    (∀ s ∈ Icc (-k) k, Canonical (H T h κ e μ) omega (mid (z s) (z (-s))) (b s)) ∧
    (∀ s ∈ Icc (-k) k, d (-s) = d s) ∧ (∀ s ∈ Icc (-k) k, b (-s) = b s) ∧
    (∀ i, SignedSecond k H1 (fun s => J T h i (d s))) ∧
    (∀ i, SignedSecond k H1 (fun s => J T h i (b s))) ∧
    (∀ i, ‖J T h i (d 0)‖ ≤ L) ∧
    (∀ i, ‖J T h i (d 0 - b 0)‖ ≤ H0*h^2) ∧
    ReferenceBounds T (2*h)⁻¹ (readout T h κ (fun _ => mid v u) 0) L

section Bound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Evenness makes the signed average equal to the positive endpoint. -/
theorem signed_radius {k A : ℝ} {F : ℝ → E} (hk : 0 ≤ k)
    (even : F (-k) = F k) (reg : SignedSecond k A F) :
    ‖F k - F 0‖ ≤ A*k^2 := by
  have he : signedError k F = F k - F 0 := by
    rw [signedError, even]
    module
  rw [← he]
  exact signed_average hk reg

/-- Site estimates with separate spatial and temporal costs. -/
theorem radius_point {h k L H0 H1 : ℝ} (hk : 0 ≤ k) (hk1 : k ≤ 1) (_hL : 0 ≤ L)
    (h1 : 0 ≤ H1) {d b : ℝ → E}
    (ed : d (-k) = d k) (eb : b (-k) = b k)
    (sd : SignedSecond k H1 d) (sb : SignedSecond k H1 b)
    (v0 : ‖d 0‖ ≤ L) (r0 : ‖d 0 - b 0‖ ≤ H0*h^2) :
    ‖d k‖ ≤ L+H1 ∧ ‖d k - b k‖ ≤ H0*h^2 + 2*H1*k^2 := by
  have hd := signed_radius hk ed sd
  have hb := signed_radius hk eb sb
  constructor
  · have hh : H1*k^2 ≤ H1 := mul_le_of_le_one_right h1 (by nlinarith only [hk,hk1])
    linarith only [norm_le_norm_sub_add (d k) (d 0), hd, hh, v0]
  · have split : d k - b k = ((d k - d 0) + (d 0 - b 0)) - (b k - b 0) := by abel
    rw [split]
    refine (norm_sub_le _ _).trans ?_
    have hsum := (norm_add_le _ _).trans (add_le_add hd r0)
    exact (add_le_add hsum hb).trans_eq (by ring)

end Bound

/-- A numerical midpoint with bounded observed velocity and a smooth
even reference family satisfy the trajectory theorem's step hypotheses. -/
theorem radius_step {T : Shifts G} {h κ e μ k L H0 H1 : ℝ} {x y u v a : Phase G}
    (hk : 0 ≤ k) (hk1 : k ≤ 1) (hL : 0 ≤ L) (h0 : 0 ≤ H0) (h1 : 0 ≤ H1)
    (profile : RadiusProfile T h κ e μ u v k L H0 H1)
    (hy : y-x = k • a) (ha : Canonical (H T h κ e μ) omega (mid y x) a)
    (speed : ∀ i, ‖J T h i a‖ ≤ L+H1) :
    StepData T h κ e μ (L+H1) x y u v k
      ((H0+2*H1)^2 * (Fintype.card G:ℝ) * (h^2+k^2)^2) := by
  obtain ⟨z,d,b,zu,zv,sec,can,ed,eb,sd,sb,v0,r0,ref⟩ := profile
  have hmem : k ∈ Icc (-k) k := ⟨neg_le_self hk, le_rfl⟩
  have hsec := sec k hmem
  have hcan := can k hmem
  rw [zv, zu] at hsec hcan
  have point (i : G) : ‖J T h i (d k)‖ ≤ L+H1 ∧
      ‖J T h i (d k - b k)‖ ≤ H0*h^2 + 2*H1*k^2 := by
    have hr := r0 i
    rw [(J T h i).map_sub] at hr ⊢
    exact radius_point hk hk1 hL h1 (d := fun s => J T h i (d s)) (b := fun s => J T h i (b s))
      (congrArg (J T h i) (ed k hmem)) (congrArg (J T h i) (eb k hmem)) (sd i) (sb i) (v0 i) hr
  refine ⟨a,b k,d k,hy,hsec,ha,hcan,?_,fun i => (point i).1,speed,?_⟩
  · have hle : L ≤ L+H1 := le_add_of_nonneg_right h1
    exact ⟨fun j i r => (ref.dw j i r).trans hle,
      fun j i l r => (ref.dy j i l r).trans hle,
      fun j i l r => (ref.dz j i l r).trans hle,
      fun j i r => (ref.rz j i r).trans hle⟩
  · have scale : H0*h^2 + 2*H1*k^2 ≤ (H0+2*H1)*(h^2+k^2) := by
      linarith only [mul_nonneg h0 (sq_nonneg k), mul_nonneg h1 (sq_nonneg h)]
    unfold defectSq mass
    calc
      _ ≤ ∑ _i : G, ((H0+2*H1)*(h^2+k^2))^2 := by
        exact Finset.sum_le_sum fun i _ =>
          pow_le_pow_left₀ (norm_nonneg _) ((point i).2.trans scale) 2
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

#print axioms RadiusProfile
#print axioms signed_radius
#print axioms radius_point
#print axioms radius_step

end EMKG.Full.PositiveStep

