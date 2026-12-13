import FourierBound
import FourierIBP

/-! A finite Fourier representation of the power of a single paired
stage. The Hilbert slots can contain differentiated fields, including
zero padding for unused frequencies. Each direction has its own
compressed symmetric flux product. A separate scalar budget covers
the part of the uncompressed pairing lost in projection. -/

noncomputable section
namespace EMKG.TimeRef
open Finset
set_option maxHeartbeats 2200000

section Projection
variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (P : Y →L[ℝ] Y) (adj : ∀ a b, inner ℝ (P a) b = inner ℝ a (P b))
    (idem : ∀ a, P (P a) = P a)
include adj idem

/-- A second cutoff Q, identity on the input w and supported inside the
projection, converts a commutator estimate into an omitted-tail bound. -/
theorem projection_tail (Q S : Y →L[ℝ] Y) (w : Y) {b : ℝ}
    (support : ∀ u, P (Q u) = Q u) (fixed : Q w = w)
    (comm : ‖Q (S w) - S (Q w)‖ ≤ b) : ‖S w - P (S w)‖ ≤ b := by
  have orth : inner ℝ (S w - P (S w)) (P (S w) - Q (S w)) = 0 := by
    rw [inner_sub_left,adj,map_sub,idem,support,sub_self]
  have tri : S w - Q (S w) = S w - P (S w) + (P (S w) - Q (S w)) := by abel
  rw [fixed, norm_sub_rev, tri] at comm
  refine le_trans ?_ comm
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_add_sq_real,orth]
  linarith only [sq_nonneg ‖P (S w) - Q (S w)‖]

/-- For a the uncompressed weighted state and b the uncompressed
principal term, the high frequency error cancels its linear growth.
The scale r can be the norm of the compressed vector J Z. -/
theorem projection_defect (a b : Y) {c m r L : ℝ}
    (hc : 0 ≤ c) (hm : 0 < m) (hr : 0 ≤ r) (budget : c^2 ≤ L/2)
    (tail : ‖a-P a‖ ≤ c/m*r) (growth : ‖b‖ ≤ c*m*r) :
    |inner ℝ (P a) (P b) - inner ℝ a b| ≤ (L/2)*r^2 := by
  rw [← adj,idem,← inner_sub_left]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [norm_sub_rev]
  refine (mul_le_mul tail growth (norm_nonneg _) (by positivity)).trans ?_
  rw [show c/m*r*(c*m*r) = c^2*r^2 by field_simp]
  exact mul_le_mul_of_nonneg_right budget (sq_nonneg _)

end Projection

structure FourierPair (ι H V : Type) [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (power length L : ℝ) where
  x : ι → V
  Ω : Finset V
  injective : Function.Injective x
  covers : ∀ i j, x i - x j ∈ Ω
  m : ℝ
  K : ℝ
  hm : 0 < m
  hK : 0 ≤ K
  χ : V → ℝ
  J : Modes ι H →L[ℝ] Modes ι H
  S : Modes ι H →L[ℝ] Modes ι H
  M : V → H →L[ℝ] H
  lip : ∀ a b, |χ a - χ b| ≤ K*‖a-b‖
  cap : ∀ a, |χ a| ≤ 1
  diag : ∀ u i, J u i = χ (m⁻¹ • x i) • u i
  conv : ∀ u i, S u i = ∑ j, M (x i-x j) (u j)
  zeroth : ∑ d ∈ Ω, ‖M d‖ ≤ L
  first : K * (∑ d ∈ Ω, ‖d‖ * ‖M d‖) ≤ L
  Z : Modes ι H
  principal : Modes ι H
  rest : Modes ι H
  isometry : ‖Z‖ = length
  represent : power = inner ℝ (S Z) (J (principal+rest))
  growth : ‖principal‖ ≤ L*m*‖Z‖
  remainder : ‖rest‖ ≤ L*‖Z‖
  q : Fin 3 → V → ℝ
  R : H →L[ℝ] H
  A : Fin 3 → V → H →L[ℝ] H
  D : Fin 3 → Modes ι H →L[ℝ] Modes ι H
  T : Fin 3 → Modes ι H →L[ℝ] Modes ι H
  freq : ∀ a i j, |q a (x i)-q a (x j)| ≤ ‖x i-x j‖
  rotation : ∀ u, ‖R u‖ ≤ ‖u‖
  linear : ∀ a d u, R (A a d u) = A a d (R u)
  skew : ∀ u v, inner ℝ (R u) v = -inner ℝ u (R v)
  derivative : ∀ a u i, D a u i = q a (x i) • R (u i)
  flux : ∀ a u i, T a u i = ∑ j, A a (x i-x j) (u j)
  coeffSym : ∀ a d u v, inner ℝ u (A a d v) = inner ℝ (A a (-d) u) v
  directions : inner ℝ (S (J Z)) principal ≤
    (∑ a : Fin 3, inner ℝ (T a (J Z)) (D a (J Z))) + (L/2)*‖J Z‖^2
  moments : (∑ a : Fin 3, ∑ d ∈ Ω, ‖d‖ * ‖A a d‖) ≤ L

section Fourier
variable {ι H V : Type} [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {power length L : ℝ}

theorem FourierPair.principal_bound (p : FourierPair ι H V power length L) :
    inner ℝ (p.S (p.J p.Z)) p.principal ≤ L*‖p.J p.Z‖^2 := by
  refine p.directions.trans ?_
  have one (a : Fin 3) : inner ℝ (p.T a (p.J p.Z)) (p.D a (p.J p.Z)) ≤
      ((∑ d ∈ p.Ω, ‖d‖ * ‖p.A a d‖)/2)*‖p.J p.Z‖^2 := by
    have sym := convolution_symmetric p.x (p.A a) (p.T a) (p.flux a) (p.coeffSym a)
    exact (le_abs_self _).trans (fourier_ibp p.x (p.q a) p.R (p.A a) (p.D a)
      (p.T a) p.Ω (p.J p.Z) p.injective p.covers (p.freq a) p.rotation
      (p.linear a) p.skew (p.derivative a) (p.flux a) sym)
  refine (add_le_add (sum_le_sum (fun a _ => one a)) le_rfl).trans ?_
  rw [← sum_mul,← sum_div]
  linarith only [mul_le_mul_of_nonneg_right p.moments (sq_nonneg ‖p.J p.Z‖)]

theorem FourierPair.bound (p : FourierPair ι H V power length L) (hL : 0 ≤ L) :
    power ≤ (L+2*L^2)*length^2 := by
  rw [p.represent]
  conv_rhs => rw [← p.isometry]
  exact fourier_power p.x p.χ p.M p.J p.S p.Ω p.Z p.principal p.rest
    p.hm p.hK hL p.injective p.covers p.lip p.cap p.diag p.conv p.zeroth
    p.first p.growth p.principal_bound p.remainder

end Fourier

/-- Representation at the stage under consideration. The same coefficient
budget L may be used for witnesses with different frequency sets. -/
def Pairing {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (z v : E) (L : ℝ) : Prop :=
  ∃ (ι H V : Type) (_ : Fintype ι) (_ : NormedAddCommGroup H)
    (_ : InnerProductSpace ℝ H) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V),
      Nonempty (FourierPair ι H V (B z v) ‖z‖ L)

theorem pairing_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : E →L[ℝ] E →L[ℝ] ℝ} {z v : E} {L : ℝ} (hL : 0 ≤ L)
    (p : Pairing B z v L) : B z v ≤ (L+2*L^2)*‖z‖^2 := by
  obtain ⟨ι,H,V,fi,hn,hi,vn,vs,⟨data⟩⟩ := p
  exact data.bound hL

#print axioms projection_tail
#print axioms projection_defect
#print axioms FourierPair.principal_bound
#print axioms FourierPair.bound
#print axioms pairing_bound
end EMKG.TimeRef
