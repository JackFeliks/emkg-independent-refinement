import WaveEnergyTools
import WaveEnergyForm

/-! Uniform control on the closed slab from positivity of the spatial metric. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical Finset
open scoped Matrix ContDiff
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 24576

open ConstraintContact Set Filter
open scoped Topology
namespace WaveEnergy
variable {f : Fields} {T : ℝ} {u v : Scalar}


theorem rate_bound (hf : RegularFields f) (hp : PeriodicFields f)
    (pd : ∀ t ∈ Icc 0 T, ∀ x ∈ cube, (q (f.X (t,x))).PosDef) (C : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc 0 T, ∀ x ∈ cube, ∀ w,
      rate f C (t,x) w ≤ K * form f (t,x) w := by
  have U : Continuous (fun p : SpaceTime × Data => p.2.1) :=
    continuous_fst.comp continuous_snd
  have V : Continuous (fun p : SpaceTime × Data => p.2.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have G i : Continuous (fun p : SpaceTime × Data => p.2.2.2 i) :=
    (continuous_apply i).comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  have A i j : Continuous (fun p : SpaceTime × Data => cone f i j p.1) :=
    (cone_test hf hp i j).left.continuous.comp continuous_fst
  have D i j : Continuous (fun p : SpaceTime × Data => adv f (cone f i j) p.1) :=
    (adv_test hf hp (cone_test hf hp i j)).left.continuous.comp continuous_fst
  have B i j : Continuous (fun p : SpaceTime × Data => dx (beta f j) i p.1) :=
    ((beta_test hf hp j).spatial i).left.continuous.comp continuous_fst
  have X i j : Continuous (fun p : SpaceTime × Data => dx (cone f i j) i p.1) :=
    ((cone_test hf hp i j).spatial i).left.continuous.comp continuous_fst
  have E : Continuous (fun p : SpaceTime × Data => form f p.1 p.2) :=
    ((U.pow 2).add (V.pow 2)).add (continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ => ((G i).mul (A i j)).mul (G j))
  have S : Continuous (fun p : SpaceTime × Data => size p.2) :=
    ((U.pow 2).add (V.pow 2)).add (continuous_finsetSum _ fun i _ => (G i).pow 2)
  have R : Continuous (fun p : SpaceTime × Data => lower f p.1 p.2) :=
    (((((continuous_const.mul U).mul V).add (continuous_const.mul
      (continuous_finsetSum _ fun i _ =>
        (continuous_finsetSum _ fun j _ => (A i j).mul (G j)).mul
          (continuous_finsetSum _ fun j _ => (B i j).mul (G j))))).add
      (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        ((G i).mul (D i j)).mul (G j))).sub
      ((continuous_const.mul V).mul (continuous_finsetSum _ fun i _ =>
        continuous_finsetSum _ fun j _ => (X i j).mul (G j)))).sub
      ((continuous_finsetSum _ fun i _ => B i i).mul E)
  exact compact_bound (form f) (rate f C) E
    ((R.add (V.pow 2)).add (continuous_const.mul (continuous_const.mul S)))
    (form_smul f) (rate_smul f C) (fun t ht x hx => form_pos hf (pd t ht x hx))

#print axioms rate_bound
end WaveEnergy
end EMKG.Full.Geometry.Charged.Jets.ADM
