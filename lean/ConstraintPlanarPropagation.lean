import ConstraintPlanarBalance
import ConstraintPlanarLink
import ConstraintPropagation

/-! Division by nowhere-zero volume factors preserves all orders of
contact. The existence of the planar parametrization is separate from
the zero-jet argument. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Planar
open Set Filter Physical Repair.Midpoint Repair.Midpoint.Gauge
open scoped ContDiff Topology Matrix
set_option maxHeartbeats 5200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

open ConstraintContact

theorem unweight {r c v : SpaceTime → ℝ} (hr : ContDiff ℝ ∞ r)
    (hv : ContDiff ℝ ∞ v) (nz : ∀ z, v z ≠ 0) (eq : ∀ z, r z = v z * c z)
    (k : ℕ) (H : Flat (k+1) r) (x : Spatial) : D k c (0,x) = 0 := by
  have R : Linked (k+1) False r 0 := by
    refine ⟨hr,contDiff_const,?_,False.elim⟩
    intro i hi y
    rw [scalar_zero_D]
    exact H i hi y
  have V₀ : Linked (k+1) False v v := ⟨hv,hv,fun _ _ _ => rfl,False.elim⟩
  have E := (R.div V₀ nz nz).agrees
  have P : (fun z => r z / v z) = c := by
    funext z
    rw [eq,mul_div_cancel_left₀ _ (nz z)]
  have Q : (fun z => (0 : SpaceTime → ℝ) z / v z) = 0 := by funext z; simp
  rw [P,Q] at E
  exact (E k (Nat.lt_succ_self k) x).trans (congrFun (scalar_zero_D k) (0,x))

namespace Realizes
variable {κ e μ T : ℝ} {m : MatterEq e μ T} {f : Fields} {R : SpaceTime → ℝ}
    (h : Realizes κ m f R)
include h

theorem jets (ht : 0 < T) (E : m.Evolution κ)
    (G : ∀ x, continuumGauss e f (0,x) = 0)
    (I : ∀ x, gravityZero κ e μ f (0,x)) : GravityJets κ e μ f := by
  have Z := m.zero_jets ht E (fun x => (h.gauss _).trans (G x))
    (fun x => (h.gravity _).mp (I x))
  intro k x
  have V := h.metric.volume_smooth
  have P := h.metric.volume_pos
  constructor
  · exact unweight (m.sC κ) ((V.pow 2).neg) (fun z => neg_ne_zero.mpr (pow_ne_zero _ (P z).ne'))
      h.scalar k (Z (k+1)).1 x
  · intro j
    by_cases hj : j = 0
    · subst j
      exact unweight (m.sM κ) ((contDiff_const (c:=(-2:ℝ))).mul V)
        (fun z => mul_ne_zero (by norm_num) (P z).ne') h.longitudinal k (Z (k+1)).2 x
    have H : momC κ e f j = 0 := funext fun z => h.transverse z j hj
    rw [H,scalar_zero_D]
    rfl

theorem propagate (ht : 0 < T) (E : m.Evolution κ)
    (G : ∀ x, continuumGauss e f (0,x) = 0)
    (I : ∀ x, gravityZero κ e μ f (0,x)) (pf : PeriodicFields f)
    (a : ∀ x ∈ cube, AnalyticAt ℝ (fieldValue f) (0,x)) :
    GravityJets κ e μ f ∧ ∃ τ ∈ Ioc 0 T, GravitySlab κ e μ τ f ∧
      ∀ k : ℕ, ∀ t ∈ Icc 0 τ, ∀ x : Spatial,
        iteratedDeriv k (fun r => hamC κ e μ f (r,x)) t = 0 ∧
        ∀ j, iteratedDeriv k (fun r => momC κ e f j (r,x)) t = 0 := by
  have J := h.jets ht E G I
  obtain ⟨τ,p,S⟩ := J.propagate h.regular pf ht a
  exact ⟨J,τ,p,S,S.derivatives h.regular p.1⟩

#print axioms jets
#print axioms propagate
end Realizes

end EMKG.Full.Geometry.Charged.Jets.Planar
