import RateObstruction
import RatePiVariation
import TimeJetFlow

/-! Initial contact with the projection that erases only the four primary
momenta. The projected fields need not solve Hamilton's equations.
The comparison of the two vector fields uses the full nonlinear spatial
operator, including the derivatives of the Hamiltonian flux. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Set Physical ConstraintContact
open scoped Matrix ContDiff
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

def erase (f : Fields) : Fields := { f with P := piPure f.P }

variable {f : Fields} {n : ℕ}

theorem erase_regular (hf : RegularFields f) : RegularFields (erase f) :=
  ⟨hf.X,piPure_smooth hf.P,hf.A,hf.φ,hf.E,hf.p,hf.det,hf.lapse⟩

theorem erase_periodic (hp : PeriodicFields f) : PeriodicFields (erase f) :=
  ⟨hp.X,piPure_periodic hp.P,hp.A,hp.φ,hp.E,hp.p⟩

theorem erase_primary (f : Fields) (z : SpaceTime) : primaryZero (erase f) z :=
  ⟨(piPure_components f.P z).2.1,fun j => congrFun (piPure_components f.P z).2.2 j⟩

theorem erase_q (f : Fields) (z : SpaceTime) : q ((erase f).P z) = q (f.P z) :=
  (piPure_components f.P z).1

theorem erase_admK (κ : ℝ) (f : Fields) : admK κ (erase f) = admK κ f := by
  funext z
  simp only [admK,erase_q]
  rfl

theorem erase_hamC (κ e μ : ℝ) (f : Fields) : hamC κ e μ (erase f) = hamC κ e μ f := by
  funext z
  rw [hamC,erase_admK]
  rfl

theorem erase_momC (κ e : ℝ) (f : Fields) (i : Axis) : momC κ e (erase f) i = momC κ e f i := by
  funext z
  rw [momC,erase_admK]
  rfl

theorem erase_H (κ e μ : ℝ) (f : Fields) : H κ e μ (erase f) = H κ e μ f := by
  funext z
  rw [H,erase_hamC]
  rfl

theorem erase_M (κ e : ℝ) (f : Fields) (i : Axis) : M κ e (erase f) i = M κ e f i := by
  funext z
  rw [M,erase_momC]
  rfl

theorem erase_gauss (e : ℝ) (f : Fields) :
    continuumGauss e (erase f) = continuumGauss e f := rfl

private theorem repack_momentum (P : V) : packInitial (q P,N P,shift P) = P := by
  have h : Real.sqrt 2 ≠ 0 := by positivity
  ext i
  fin_cases i <;> first | rfl | exact div_one _ | exact div_mul_cancel₀ _ h

theorem erase_momentum (hf : RegularFields f) (P : PrimaryFlat f n) :
    Contact n f.P (erase f).P := by
  let Q : SpaceTime → Axis → Axis → ℝ := fun z i j => q (f.P z) i j
  let B : SpaceTime → Spatial := fun z i => πB f i z
  have A : ContDiff ℝ ∞ Q := contDiff_pi.mpr fun i => contDiff_pi.mpr fun j =>
    contDiff_iff_contDiffAt.mpr fun _ => cd_q hf.P.contDiffAt i j
  have C : ContDiff ℝ ∞ B := contDiff_pi.mpr (πB_smooth hf)
  have L : Contact n (πN f) 0 := Linked.agrees (asZ (πN_smooth hf) P.1)
  have S : Contact n B 0 := contact_pi C contDiff_const fun i =>
    Linked.agrees (asZ (πB_smooth hf i) (P.2 i))
  have J := L.pair S (πN_smooth hf) contDiff_const C contDiff_const
  have D : Contact n Q Q := fun _ _ _ => rfl
  have Z : ContDiff ℝ ∞ (fun _ : SpaceTime => ((0,0) : ℝ × Spatial)) := contDiff_const
  have K := D.pair J A A ((πN_smooth hf).prodMk C) Z
  have I := K.comp (A.prodMk ((πN_smooth hf).prodMk C)) (A.prodMk Z)
    (F:=packInitial) (fun _ => packInitial.contDiff.contDiffAt)
    (fun _ => packInitial.contDiff.contDiffAt)
  change Contact n (fun z => packInitial (q (f.P z),N (f.P z),shift (f.P z))) (erase f).P at I
  simpa only [repack_momentum] using I

theorem erase_contact (hf : RegularFields f) (P : PrimaryFlat f n) :
    Contact n (fieldValue f) (fieldValue (erase f)) := by
  have X : Contact n f.X f.X := fun _ _ _ => rfl
  have E := erase_regular hf
  have A := X.pair (erase_momentum hf P) hf.X hf.X hf.P E.P
  have B : Contact n (fun z => (fieldValue f z).2) (fun z => (fieldValue f z).2) :=
    fun _ _ _ => rfl
  exact A.pair B (hf.X.prodMk hf.P) (E.X.prodMk E.P)
    (field_smooth hf).snd (field_smooth hf).snd

theorem erase_flux (κ e μ : ℝ) (hf : RegularFields f) (P : PrimaryFlat f n) :
    Contact n (continuumFlux κ e μ f) (continuumFlux κ e μ (erase f)) :=
  (erase_contact hf P).flux κ e μ hf (erase_regular hf)

theorem erase_flow (κ e μ : ℝ) (hf : RegularFields f) (P : PrimaryFlat f n) :
    Contact n (flow κ e μ f) (flow κ e μ (erase f)) :=
  (erase_contact hf P).hamiltonian κ e μ hf (erase_regular hf)

#print axioms erase_primary
#print axioms erase_H
#print axioms erase_M
#print axioms erase_contact
#print axioms erase_flow
end EMKG.Full.Geometry.Charged.Jets.ADM
