import Uncapped
import Shrink
import Retraction
import VectorField

/-! A genuine midpoint root, obtained without assuming a numerical trajectory.
BallFP and the slotwise fast-direction estimate are explicit inputs. -/

noncomputable section
namespace EMKG.Full.PositiveStep
open Set Relative Repair.JetVariation
open Repair.Midpoint (mid)
open Repair.Midpoint.Gauge (Shifts)
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192

theorem next_node (U : Region) (κ e μ L : ℝ) (hκ : κ ≠ 0) (he : e ≠ 0)
    (hp : ∀ X ∈ U.chart, (Physical.q X).PosDef) (ht : ∀ X ∈ U.chart, Timelike X)
    (law : SplitLaw U κ e μ L) :
    ∃ η δ Z : ℝ, 0 < η ∧ 0 < δ ∧ 0 < Z ∧
    ∀ {I : Type} [Fintype I] (T : Shifts I) (h k M ρ : ℝ) (x u v : Phase I),
      |h| ≤ η → h ≠ 0 → 0 ≤ k → k ≤ δ → Commuting T → BallFP T h →
      0 < ρ → BufferAt U T h u ρ → BufferAt U T h v ρ →
      Compare T h κ e μ L k M u v →
      defectSq T h (x-u) ≤ (ρ/8)^2 → Z*(defectSq T h (x-u)+M) < (ρ/4)^2 →
      ∃ y, Inside T h U y ∧ Update T h κ e μ k x y := by
  obtain ⟨η,δ,Z,hη,hδ,hZ,elim⟩ := no_escape U κ e μ L hκ he hp ht law
  refine ⟨η,δ,Z,hη,hδ,hZ,?_⟩
  intro I _ T h k M ρ x u v sh hh hk sk comm fp hr bu bv cmp small margin
  obtain ⟨V,cv,can⟩ := field_exists T h κ e μ U
  obtain ⟨d,b,dv,hb,ref,fd,res⟩ := cmp
  let p := x-u
  have xp : u+p = x := add_sub_cancel _ _
  let stage := fun q => mid (v+q) (u+p)
  let g := fun q => p + k • (V (stage q)-d)
  let ball := {q | defectSq T h (q-p) ≤ (ρ/4)^2}
  have endpoints (q : Phase I) (hq : q ∈ ball) :
      Inside T h U (u+p) ∧ Inside T h U (v+q) := by
    have a := (shrink_inside bu bv hr (p:=p) (q:=q) small hq zero_le_one le_rfl).2.2
    simpa only [one_smul,add_sub_cancel] using a
  have mem (q : Phase I) (hq : q ∈ ball) : Inside T h U (stage q) :=
    inside_mid T h U _ _ (endpoints q hq).1 (endpoints q hq).2
  have cc : ContinuousOn g ball := by
    have cs : Continuous stage := by unfold stage mid; fun_prop
    have cf : ContinuousOn (fun q => V (stage q)) ball :=
      cv.comp cs.continuousOn (fun q hq => mem q hq)
    exact continuousOn_const.add (continuousOn_const.smul (cf.sub continuousOn_const))
  obtain ⟨q,l,hq,hl,le,scale,fixed⟩ := ball_alternative fp p (show 0 < ρ/4 by positivity) g cc
  let u' := mid v u + l • (u - mid v u)
  let v' := mid v u + l • (v - mid v u)
  obtain ⟨iu,iv,ix,iy⟩ := shrink_inside bu bv hr (p:=p) (q:=q) small hq hl.le le
  have smid : mid v' u' = mid v u := by unfold u' v' mid; module
  have amid : mid (v'+q) (u'+p) = stage q := by unfold stage u' v' mid; module
  have dv' : v'-u' = (l*k) • d := by
    calc
      _ = l • (v-u) := by unfold u' v'; module
      _ = _ := by rw [dv,mul_smul]
  have dy : (v'+q)-(u'+p) = (l*k) • V (stage q) := by
    calc
      _ = v'-u'+(q-p) := by abel
      _ = _ := by rw [dv',scale]; unfold g; module
  have cand : Update T h κ e μ (l*k) (u'+p) (v'+q) :=
    ⟨_,dy,by rw [amid]; exact can _ (mem q hq)⟩
  have cmp' : Compare T h κ e μ L (l*k) M u' v' :=
    ⟨d,b,dv',by rw [smid]; exact hb,by rw [smid]; exact ref,fd,res⟩
  have jump := elim T h (l*k) M (ρ/4) (u'+p) (v'+q) u' v' sh hh (mul_nonneg hl.le hk)
    ((mul_le_of_le_one_left hk le).trans sk) comm ix iy iu iv cand cmp'
  simp only [add_sub_cancel_left] at jump
  have root := fixed (jump margin)
  have realStep : (v+q)-(u+p) = k • V (stage q) := by
    have dq : q-p = k • (V (stage q)-d) := by
      exact (congrArg (fun z => z-p) root).trans (add_sub_cancel_left p _)
    calc
      _ = v-u+(q-p) := by abel
      _ = _ := by rw [dv,dq]; module
  refine ⟨v+q,(endpoints q hq).2,?_⟩
  rw [← xp]
  exact ⟨_,realStep,can _ (mem q hq)⟩

#print axioms next_node
end EMKG.Full.PositiveStep
