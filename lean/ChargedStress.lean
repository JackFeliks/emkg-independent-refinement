import ScalarOneForm
import ChargedCurrent
import BianchiVolume

/-! Local exchange of Lorentz force between the Maxwell and complex charged
scalar stresses. All field equations and derivatives use the common coordinate chart. -/
noncomputable section
namespace EMKG.Full.Geometry.Subsidiary
open scoped Matrix ContDiff
open Finset
set_option maxHeartbeats 1500000

def massPotential (μ : ℝ) (u v : Field) : Field := fun z => μ^2*(u z^2+v z^2)/2

def scalarStress (e μ : ℝ) (Q : EndField) (A : OneForm) (u v : Field) : Tensor :=
  oneStress Q (chargedGrad e A u v) + oneStress Q (chargedGrad (-e) A v u) -
    traceTensor (massPotential μ u v)

def totalStress (e μ : ℝ) (Q : EndField) (A : OneForm) (u v : Field) : Tensor :=
  emStress Q (faraday A) + scalarStress e μ Q A u v

/-- Contravariant electric current for Dφ = ∂φ + ie Aφ. -/
def scalarCurrent (e : ℝ) (Q : EndField) (A : OneForm) (u v : Field) (a : Index)
    (z : SpaceTime) : ℝ := e*(u z*raiseOne Q (chargedGrad (-e) A v u) a z -
    v z*raiseOne Q (chargedGrad e A u v) a z)

/-- The real and imaginary parts of D_a D^a φ - μ²φ = 0. -/
def ChargedKGAt (e μ : ℝ) (Γ : Index → EndField) (Q : EndField) (A : OneForm)
    (u v : Field) (z : SpaceTime) : Prop :=
  let w := chargedGrad e A u v
  let y := chargedGrad (-e) A v u
  (divOne Γ Q w z = e*(∑ a,A a z*raiseOne Q y a z)+μ^2*u z) ∧
  (divOne Γ Q y z = -e*(∑ a,A a z*raiseOne Q w a z)+μ^2*v z)

private theorem divMixed_add (Γ : Index → EndField) {P S : Tensor}
    (hp : ∀ a b, ContDiff ℝ ∞ (P a b)) (hs : ∀ a b, ContDiff ℝ ∞ (S a b))
    (j : Index) (z : SpaceTime) :
    divMixed Γ (P+S) j z = divMixed Γ P j z + divMixed Γ S j z := by
  let X : EndField := fun y a b => P a b y
  let Y : EndField := fun y a b => S a b y
  have E (a : Index) : mixedD Γ (P+S) a a j z = mixedD Γ P a a j z + mixedD Γ S a a j z := by
    change mixedD Γ (matrixComponents (X+Y)) a a j z =
      mixedD Γ (matrixComponents X) a a j z + mixedD Γ (matrixComponents Y) a a j z
    simp only [mixedD_matrix]
    have h : covExterior Γ a (X+Y) = covExterior Γ a X + covExterior Γ a Y := by
      unfold covExterior
      rw [md_add (show smoothEnd X from hp) (show smoothEnd Y from hs)]
      noncomm_ring
    rw [h]; rfl
  simp only [divMixed,E,sum_add_distrib]

theorem smooth_oneStress {Q : EndField} (hq : smoothEnd Q) {w : OneForm}
    (hw : ∀ a, ContDiff ℝ ∞ (w a)) (a j : Index) : ContDiff ℝ ∞ (oneStress Q w a j) := by
  have hR (b : Index) : ContDiff ℝ ∞ (raiseOne Q w b) :=
    ContDiff.sum (fun k _ => (hq b k).mul (hw k))
  simp_rw [funext (oneStress_eq Q w a j)]
  apply (hR a).mul (hw j) |>.sub
  by_cases he : a=j
  · simp only [if_pos he]
    exact (ContDiff.sum (fun k _ => (hR k).mul (hw k))).div_const 2
  · simp only [if_neg he]
    exact contDiff_const

theorem smooth_scalarStress (e μ : ℝ) {Q : EndField} (hq : smoothEnd Q) {A : OneForm}
    (hA : ∀ a, ContDiff ℝ ∞ (A a)) {u v : Field} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (a j : Index) : ContDiff ℝ ∞ (scalarStress e μ Q A u v a j) :=
  ((smooth_oneStress hq (smooth_chargedGrad e hA hu hv) a j).add
    (smooth_oneStress hq (smooth_chargedGrad (-e) hA hv hu) a j)).sub
  (smoothTraceTensor ((contDiff_const.mul ((hu.pow 2).add (hv.pow 2))).div_const 2) a j)

theorem smooth_emStress {Q : EndField} (hq : smoothEnd Q) {F : EndField} (hf : smoothEnd F)
    (a j : Index) : ContDiff ℝ ∞ (emStress Q F a j) := by
  let M := raiseFaraday Q F * F
  have hM : smoothEnd M := ((hq.mul hf).mul hq).mul hf
  have hn : ContDiff ℝ ∞ (fun w => (M w).trace) := ContDiff.sum (fun b _ => hM b b)
  exact ((central_smooth (hn.mul contDiff_const)) a j).sub (hM a j)

theorem smooth_totalStress (e μ : ℝ) {Q : EndField} (hq : smoothEnd Q) {A : OneForm}
    (hA : ∀ a, ContDiff ℝ ∞ (A a)) {u v : Field} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (a j : Index) : ContDiff ℝ ∞ (totalStress e μ Q A u v a j) :=
  (smooth_emStress hq (smooth_faraday hA) a j).add (smooth_scalarStress e μ hq hA hu hv a j)

private theorem raise_exchange {Q : EndField} (hs : trans Q = Q)
    (w y : OneForm) (z : SpaceTime) :
    (∑ a, raiseOne Q w a z*y a z) = ∑ a, raiseOne Q y a z*w a z := by
  simp only [raiseOne,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  have E : Q z b a = Q z a b := congrArg (fun M : EndField => M z a b) hs
  rw [E]
  ring

theorem scalar_stress_divergence (e μ : ℝ) (Γ : Index → EndField) (ht : TorsionFree Γ)
    {Q : EndField} (hq : smoothEnd Q) (hc : ParallelInverse Γ Q) (hs : trans Q = Q)
    {A : OneForm} (hA : ∀ b, ContDiff ℝ ∞ (A b)) {u v : Field}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (j : Index) (z : SpaceTime)
    (hkg : ChargedKGAt e μ Γ Q A u v z) :
    divMixed Γ (scalarStress e μ Q A u v) j z =
    ∑ a, faraday A z a j * scalarCurrent e Q A u v a z := by
  let w := chargedGrad e A u v
  let y := chargedGrad (-e) A v u
  have hw := smooth_chargedGrad e hA hu hv
  have hy := smooth_chargedGrad (-e) hA hv hu
  have hP : ContDiff ℝ ∞ (massPotential μ u v) :=
    (contDiff_const.mul ((hu.pow 2).add (hv.pow 2))).div_const 2
  have W := oneStress_divergence Γ ht hq hc hs hw j z
  have Y := oneStress_divergence Γ ht hq hc hs hy j z
  change divMixed Γ (oneStress Q w) j z = _ at W
  change divMixed Γ (oneStress Q y) j z = _ at Y
  unfold scalarStress
  rw [divMixed_sub Γ (P := oneStress Q (chargedGrad e A u v) + oneStress Q (chargedGrad (-e) A v u)) (fun a b => ((smooth_oneStress hq hw a b).add
    (smooth_oneStress hq hy a b)).differentiable (by simp))
    (fun a b => (smoothTraceTensor hP a b).differentiable (by simp)),
    divMixed_add Γ (smooth_oneStress hq hw) (smooth_oneStress hq hy),
    divMixed_trace, W,Y]
  rw [show coordD j (massPotential μ u v) z = _ from charged_mass_derivative μ e A hu hv j z]
  simp_rw [charged_curl e hA hu hv,charged_curl (-e) hA hv hu,neg_neg]
  rw [hkg.1,hkg.2]
  have H := scalar_force_algebra e μ (u z) (v z)
    (fun a => raiseOne Q w a z) (fun a => raiseOne Q y a z) (fun a => w a z)
    (fun a => y a z) (fun a => A a z) (fun a => faraday A z a j) j (raise_exchange hs w y z)
  convert H using 1
  dsimp only [w,y]
  simp only [sub_eq_add_neg, neg_mul, mul_neg, neg_neg, mul_add, sum_add_distrib, sum_neg_distrib]
  ring
  rfl

/-- The two Lorentz force terms cancel with the same current and opposite index order. -/
theorem total_stress_conserved (e μ : ℝ) (Γ : Index → EndField) (ht : TorsionFree Γ)
    {Q : EndField} (hq : smoothEnd Q) (hc : ParallelInverse Γ Q) (hs : trans Q = Q)
    {A : OneForm} (hA : ∀ b, ContDiff ℝ ∞ (A b)) {u v : Field}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (j : Index) (z : SpaceTime)
    (hkg : ChargedKGAt e μ Γ Q A u v z)
    (hm : ∀ b, maxwellSource Γ Q (faraday A) b z = scalarCurrent e Q A u v b z) :
    divMixed Γ (totalStress e μ Q A u v) j z = 0 := by
  unfold totalStress
  rw [divMixed_add Γ (smooth_emStress hq (smooth_faraday hA)) (smooth_scalarStress e μ hq hA hu hv)]
  have he := maxwell_stress_divergence Γ ht hq hc hs hA _ j z hm
  change divMixed Γ (emStress Q (faraday A)) j z = _ at he
  rw [he,scalar_stress_divergence e μ Γ ht hq hc hs hA hu hv j z hkg,← sum_add_distrib]
  exact sum_eq_zero fun b _ => by
    have sk : faraday A z b j = -faraday A z j b :=
      congrArg (fun M : EndField => M z j b) (faraday_skew A)
    rw [sk]; ring

end EMKG.Full.Geometry.Subsidiary
