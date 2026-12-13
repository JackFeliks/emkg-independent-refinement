import EMKGPropagation
import BianchiRicciSymmetry

/-! Conversion from covariant Ricci and the scalar wave operator to the full
mixed Einstein, Maxwell and charged Klein–Gordon equations for a real massless field. -/
noncomputable section
namespace EMKG.Full.Geometry.Gowdy.Spacetime
open Subsidiary
open scoped Matrix ContDiff
set_option maxHeartbeats 1500000
private theorem d_zero (i : Index) (z : SpaceTime) : Subsidiary.coordD i (0 : Field) z = 0 :=
  (coordD_fderiv i (differentiable_const (0:ℝ)) z).trans (by simp)

theorem real_massless_stress (e : ℝ) (Q : EndField) (φ : Field) (a b : Index) (z : SpaceTime) :
    totalStress e 0 Q 0 φ 0 a b z = oneStress Q (fun i => Subsidiary.coordD i φ) a b z := by
  have far : faraday 0 = 0 := by funext p i j; simp [faraday,d_zero]
  have grad : chargedGrad e 0 φ 0 = fun i => Subsidiary.coordD i φ := by funext i p; simp [chargedGrad]
  have imag : chargedGrad (-e) 0 0 φ = 0 := by funext i p; simp [chargedGrad,d_zero]
  have pot : massPotential 0 φ 0 = 0 := by funext p; simp [massPotential]
  simp [totalStress,scalarStress,far,grad,imag,pot,traceTensor,emStress,raiseFaraday,matrixComponents,
    central,oneStress_eq,raiseOne]

theorem real_einstein {g Q : EndField} (κ e : ℝ) (φ : Field) (hs : trans Q = Q)
    (ric : ∀ z i j, covariantRicci (leviCivita g Q) z i j = κ/2 *
      Subsidiary.coordD i φ z * Subsidiary.coordD j φ z) (a j : Index) (z : SpaceTime) :
    einsteinOf g Q a j z = κ/2 * totalStress e 0 Q 0 φ 0 a j z := by
  let W : OneForm := fun b => Subsidiary.coordD b φ
  let G := leviCivita g Q
  let U := raisedCurvature G Q
  have M (b l : Index) : mixedRicci U b l z = κ/2 * (raiseOne Q W b z * W l z) := by
    have H := congrArg (fun F : EndField => F z b l) (mixedRicci_matrix (Γ:=G) hs)
    change mixedRicci U b l z = ∑ n, Q z b n * covariantRicci G z n l at H
    rw [H]
    unfold G
    simp only [ric,raiseOne,Finset.sum_mul,Finset.mul_sum,W]
    apply Finset.sum_congr rfl
    intro n _
    ring
  have S : scalarRicci U z = κ/2*(∑ b, raiseOne Q W b z * W b z) := by
    simp only [scalarRicci,M,Finset.mul_sum]
  rw [real_massless_stress,oneStress_eq]
  change mixedRicci U a j z - traceTensor (fun p => scalarRicci U p / 2) a j z = _
  rw [M]
  by_cases h : a=j <;> simp [traceTensor,h,S,W]
  ring

theorem real_maxwell (e : ℝ) (Q : EndField) (Γ : Index → EndField) (φ : Field)
    (j : Index) (z : SpaceTime) :
    maxwellSource Γ Q (faraday 0) j z = scalarCurrent e Q 0 φ 0 j z := by
  have far : faraday 0 = 0 := by funext p i j; simp [faraday,d_zero]
  have imag : chargedGrad (-e) 0 0 φ = 0 := by funext i p; simp [chargedGrad,d_zero]
  have mdzero (a : Index) : md a (0:EndField) = 0 := by funext p i j; exact d_zero a p
  simp [maxwellSource,far,upperD,raiseFaraday,mdzero,scalarCurrent,imag,raiseOne]

theorem real_kg {Q : EndField} {Γ : Index → EndField} (e : ℝ) (φ : Field) (z : SpaceTime)
    (harm : ∀ b, (∑ i, ∑ j, Q z i j * Γ i z b j)=0)
    (wave : (∑ i, ∑ j, Q z i j * Subsidiary.coordD i (Subsidiary.coordD j φ) z)=0) :
    ChargedKGAt e 0 Γ Q 0 φ 0 z := by
  let w : OneForm := fun i => Subsidiary.coordD i φ
  have grad : chargedGrad e 0 φ 0 = w := by funext i p; simp [chargedGrad,w]
  have imag : chargedGrad (-e) 0 0 φ = 0 := by funext i p; simp [chargedGrad,d_zero]
  have D (a : Index) : oneD Γ a 0 = 0 := by funext j p; simp [oneD,d_zero]
  have C : (∑ i, ∑ j, Q z i j * (∑ b, Γ i z b j * w b z))=0 := by
    calc _ = ∑ i, ∑ j, ∑ b, Q z i j * Γ i z b j * w b z := by
                simp only [Finset.mul_sum,mul_assoc]
         _ = ∑ b, (∑ i, ∑ j, Q z i j * Γ i z b j) * w b z := by
                simp only [Finset.sum_mul]
                conv_lhs => arg 2; intro i; rw [Finset.sum_comm]
                rw [Finset.sum_comm]
         _ = 0 := by simp only [harm,zero_mul,Finset.sum_const_zero]
  have div : divOne Γ Q w z = 0 := by
    simp only [divOne,raiseOne,oneD,mul_sub,Finset.sum_sub_distrib,C,sub_zero]
    exact wave
  have zero : divOne Γ Q 0 z = 0 := by simp [divOne,D,raiseOne]
  simp [ChargedKGAt,grad,imag,div,zero]

end EMKG.Full.Geometry.Gowdy.Spacetime
