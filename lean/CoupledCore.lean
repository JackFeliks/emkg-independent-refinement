import CoupledSymbol
import Algebra
import EnergyTube

/-! Feed the two physical block identities and the infinite convolution
estimate into the strong nonlinear stage estimate. -/
noncomputable section
namespace EMKG.Uniform
open Finset TimeRef Full Relative MeasureTheory
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192

structure PhysicalCore (ι H Y : Type) [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (s : ℕ) (m C L : ℝ) where
  x : ι → Freq
  Ω : Finset Freq
  E : Modes ι H →L[ℝ] Y
  P : Y →L[ℝ] Modes ι H
  J : Modes ι H →L[ℝ] Modes ι H
  S : Y →L[ℝ] Y
  B : Fin 3 → Y →L[ℝ] Y
  D : Fin 3 → Modes ι H →L[ℝ] Modes ι H
  R : H →L[ℝ] H
  A : Fin 3 → Freq → H →L[ℝ] H
  out : Y →ₗ[ℝ] Freq → H
  χ : Freq → ℝ
  M : Freq → H →L[ℝ] H
  hx : Function.Injective x
  covers : ∀ i j, x i-x j ∈ Ω
  band : ∀ i, ‖x i‖ ≤ 2*m
  incl : ∀ v, ‖E v‖ ≤ ‖v‖
  coeff : ∀ a, ‖B a‖ ≤ L
  adj : ∀ y h, inner ℝ (P y) h = inner ℝ y (E h)
  κ : ℝ
  e : ℝ
  μ : ℝ
  hκ : κ ≠ 0
  X : Type
  [meas : MeasurableSpace X]
  ν : Measure X
  j : X → OJet
  hp : ∀ᵐ r ∂ν, (Physical.q (j r).1.1).PosDef
  hn : ∀ᵐ r ∂ν, 0 < Physical.N (j r).1.1
  eval : Y → X → CoupledSymbol.State
  metric : ∀ u v, inner ℝ u (S v) = ∫ r, CoupledSymbol.S κ e μ (j r) (eval u r) (eval v r) ∂ν
  field : ∀ a v, ∀ᵐ r ∂ν, eval (B a v) r = CoupledSymbol.B κ e μ (j r) (MatterSymbol.axis a) (eval v r)
  cap : ∀ v, ‖R v‖ ≤ ‖v‖
  linear : ∀ a d v, R (A a d v) = A a d (R v)
  skew : ∀ u v, inner ℝ (R u) v = -inner ℝ u (R v)
  diag : ∀ a u i, D a u i = ((x i a : ℤ) : ℝ) • R (u i)
  conv : ∀ a u i, compressedFlux E P S (B a) u i = ∑ j, A a (x i - x j) (u j)
  bounded : ∀ n, |χ n| ≤ 1
  lip : ∀ n p, |χ n - χ p| ≤ ‖n-p‖/m
  iso : ∀ v, HasSum (fun n => ‖out v n‖^2) (‖v‖^2)
  lifted : ∀ v n, out (E (J (P v))) n = χ n • out v n
  cut : ∀ z j, J z j = χ (x j) • z j
  smul : ∀ z n, out (S (E z)) n = ∑ j, M (n-x j) (z j)
  b : ℝ
  hb : 0 ≤ b
  le : b ≤ L
  inc : gain C s * b * b ≤ L
  β : Coeff H
  sobM : ∀ W, Budget s W (fun n => ‖M n‖) b
  sobB : ∀ a W, Budget s W (fun n => ‖β a n‖) b
  prod : ∀ a n, HasSum (fun j => (M (n-j)).comp (β a j)) (A a n)

variable {ι H Y : Type} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {s : ℕ} {m C L : ℝ}


attribute [local instance] PhysicalCore.meas

def PhysicalCore.toCore (d : PhysicalCore ι H Y s m C L) (hs : 4 ≤ s) (hc : 0 ≤ C)
    (mom : Moment C) : Core ι H Y s m C L := by
  have symm := CoupledSymbol.ambient d.κ d.e d.μ d.hκ d.ν d.j d.hp d.hn d.eval d.S d.B
    d.metric d.field
  refine ⟨d.x,d.Ω,d.E,d.P,d.J,d.S,d.B,d.D,d.R,d.A,d.out,d.χ,d.M,d.hx,d.covers,d.band,
    d.incl,d.coeff,d.adj,symm.1,symm.2,d.cap,d.linear,d.skew,d.diag,d.conv,?_,d.bounded,d.lip,
    d.iso,d.lifted,d.cut,d.smul,?_⟩
  · intro a
    have h := algebra mom d.hb d.hb hs d.M (d.β a)
      (fun n j => (d.M (n-j)).comp (d.β a j)) (d.A a) d.sobM (d.sobB a)
      (fun n j => ContinuousLinearMap.opNorm_comp_le _ _) (d.prod a) d.Ω
    unfold Budget at h ⊢
    have g := gain_nonneg hc s
    have b := d.hb
    exact h.trans (pow_le_pow_left₀ (by positivity) d.inc 2)
  · intro Ω
    have h := d.sobM Ω
    unfold Budget at h ⊢
    exact h.trans (pow_le_pow_left₀ d.hb d.le 2)

theorem PhysicalCore.energy (q : PhysicalCore ι H Y s m C L) (hs : 4 ≤ s) (hc : 1 ≤ C)
    (mom : Moment C) (hm : 0 < m) (z : Modes ι H)
    (d : Stage (q.toCore hs (zero_le_one.trans hc) mom) z) :
    let p := q.toCore hs (zero_le_one.trans hc) mom
    inner ℝ (p.P (p.S (p.E z))) (p.J (p.field d.M d.u d.f - p.field d.N d.v d.g)) ≤
      (cost s C L + 2*(cost s C L)^2)*‖z‖^2 :=
  d.power hs hm hc (q.hb.trans q.le) mom

#print axioms PhysicalCore.toCore
#print axioms PhysicalCore.energy
end EMKG.Uniform
