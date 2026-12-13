import TubeLimit
import ExactSlices
import EnergyTube
import Observation
import Embedding

/-! Spatial orders σ, σ+1 and σ+2 cover velocity comparison,
metric motion and strong stage energy respectively. All constants
are chosen before choosing the cutoff. -/
noncomputable section
namespace EMKG.Full.PositiveStep
open Set Relative TimeRef Repair.JetVariation EMKG.Uniform
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192
variable {D : Type}

/-- A fixed constant from the summable lattice weight. -/
def lattice : ℝ := Classical.choose moment_exists
theorem lattice_spec : 1 ≤ lattice ∧ Uniform.Moment lattice :=
  Classical.choose_spec moment_exists

def samplingScale := Classical.choose fourier_embedding

theorem sampler_estimate {σ : ℕ} (hσ : 4 ≤ σ) {v : Spatial → CanonicalPoint} {b : ℝ}
    (hb : 0 ≤ b) (test : FourierSize σ v b) (n : ℕ) (i : Grid n) :
    ‖J (moves n) (spacing n) i (sliceSampler n v)‖ ≤ 2*(samplingScale*b) := by
  have sc : 1 ≤ samplingScale := (Classical.choose_spec fourier_embedding).1
  obtain ⟨hu,hl,hp⟩ := (Classical.choose_spec fourier_embedding).2 σ hσ v b hb test
  exact observed_sampler n i v (samplingScale*b) (by positivity) hu hl hp

def FourierData (σ : ℕ) (κ e μ t b c C r : ℝ) (f : Fields) (K : Set D)
    (Z : D × ProfilePoint → Jet) (V : D × ProfilePoint → CanonicalPoint)
    (R : ℝ × (D × ProfilePoint) → CanonicalPoint) (N m : ℕ) (k : ℝ) : Prop :=
  ∃ (E W X Y : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
    (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W)
    (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
    (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y)
    (F : E → E) (M : E → Form E) (weak : E →ₗ[ℝ] W)
    (y : ℕ → E) (O : Window X m) (I : Window Y m)
    (ℓ : E →ₗ[ℝ] X) (p : E →ₗ[ℝ] Y) (G : Y → X)
    (L : X →ₗ[ℝ] Spatial → CanonicalPoint),
    HasBallFP E ∧ Uniform.Local (σ+1) m lattice b F M weak y N c C r ∧
    ExactSlices (σ+2) κ e μ t f F y N m k b ∧
    (∀ v, ‖ℓ v‖ ≤ ‖v‖) ∧
    (∀ v, FourierSize σ (L v) (b*‖v‖)) ∧
    (∀ j ≤ N, ∃ v, L v = canonicalSlice f (j*k) ∧ ℓ (y j) = O.op v ∧ O.Moment b v) ∧
    (∀ j < N, ∀ w, ‖w-avg (y j) (y (j+1))‖ ≤ r →
      ∃ d ∈ K, ∃ (g : Fields) (s : ℝ), RegularFields g ∧ PeriodicFields g ∧
        EncodesSlice κ e μ t Z V R d g ∧ s ∈ Icc 0 t ∧ L (ℓ w) = canonicalSlice g s ∧
        L (G (p w)) = canonicalSlice (asFields (euler (continuumFlux κ e μ g))) s ∧
        ℓ (F w) = O.op (G (I.op (p w))) ∧ I.Moment b (p w) ∧ O.Moment b (G (I.op (p w))) ∧
        FieldImage σ b ‖I.op (p w) - p w‖ (G (I.op (p w)) - G (p w)))


def sampleCost (σ : ℕ) (b : ℝ) := 2*samplingScale*b + lossCost σ lattice b

def moveCost (σ : ℕ) (b C : ℝ) := C + speedCost (σ+1) lattice b

def defectCost (σ : ℕ) (b : ℝ) :=
  let A := timeCost (σ+2) lattice b
  A + A^2 + A

theorem budgets (σ : ℕ) {b C : ℝ} (hb : 1 ≤ b) (hC : 0 ≤ C) :
    b ≤ sampleCost σ b ∧ 0 ≤ moveCost σ b C ∧
    0 ≤ stageCost (σ+1) lattice b ∧ 0 ≤ timeCost (σ+2) lattice b ∧ 0 ≤ defectCost σ b := by
  have sc : 1 ≤ samplingScale := (Classical.choose_spec fourier_embedding).1
  have hm := zero_le_one.trans lattice_spec.1
  have h := zero_le_one.trans hb
  have g := gain_nonneg hm (σ+1)
  have f := cost_nonneg ((σ+1)+1) hm h
  have l := h.trans (loss_ge (s:=σ+2) hm h)
  have tc : 0 ≤ timeCost (σ+2) lattice b := by unfold timeCost; positivity
  exact ⟨(loss_ge hm h).trans (le_add_of_nonneg_left (by positivity)),
    by unfold moveCost speedCost; positivity,
    by unfold stageCost; positivity,tc,by unfold defectCost; dsimp; positivity⟩

theorem FourierData.toTube {σ : ℕ} {κ e μ t b c C r : ℝ} {f : Fields} {K : Set D}
    {Z : D × ProfilePoint → Jet} {V : D × ProfilePoint → CanonicalPoint}
    {R : ℝ × (D × ProfilePoint) → CanonicalPoint} {N m : ℕ} {k : ℝ}
    (hσ : 4 ≤ σ) (hb : 1 ≤ b) (hC : 0 ≤ C)
    (law : ContinuumLaw κ e μ t f) (hk : 0 < k) (sk : k*moveCost σ b C ≤ 1)
    (time : (N:ℝ)*k ≤ t) (hm : 0 < m) (kt : (m:ℝ)⁻¹ ≤ k^2)
    (data : FourierData σ κ e μ t b c C r f K Z V R N m k) :
    TubeData κ e μ t (sampleCost σ b) c (moveCost σ b C) (stageCost (σ+1) lattice b)
      (defectCost σ b) r f K Z V R N m k := by
  obtain ⟨E,W,X,Y,_,_,_,_,_,_,_,_,F,M,weak,y,O,I,ℓ,p,G,L,fp,loc,path,low,obs,nodes,stages⟩ := data
  obtain ⟨hi,_,_,tc,_⟩ := budgets σ hb hC
  have pb := zero_le_one.trans hb
  obtain ⟨hc,mom⟩ := lattice_spec
  have mc := zero_le_one.trans hc
  have ex := exact_slices (show 4 ≤ σ+2 by omega) mom mc pb path
  have ok := projected_consistency law hk time hm kt (projected_of_filter ex)
  have tube := loc.tube (Nat.le_succ_of_le hσ) (by exact_mod_cast hm) hc pb mom hk sk tc hC ok
  refine ⟨E,W,X,Y,_,_,_,_,_,_,_,_,F,M,weak,y,O,I,ℓ,p,G,L,fp,tube,low,?_,?_,?_⟩
  · intro n _ i v
    have le : 2*samplingScale*b ≤ sampleCost σ b :=
      le_add_of_nonneg_right (pb.trans (loss_ge mc pb))
    refine (sampler_estimate hσ (mul_nonneg pb (norm_nonneg v)) (obs v) n i).trans ?_
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right le (norm_nonneg _)
  · intro j hj
    obtain ⟨v,hv,eq,mv⟩ := nodes j hj
    exact ⟨v,hv,eq,Window_increase pb hi mv⟩
  · intro j hj w hw
    obtain ⟨d,hd,g,s,hg,pg,rep,hs,state,vel,field,mv,mg,change⟩ := stages j hj w hw
    have sc : 1 ≤ samplingScale := (Classical.choose_spec fourier_embedding).1
    have le : lossCost σ lattice b ≤ sampleCost σ b := le_add_of_nonneg_left (by positivity)
    exact ⟨d,hd,g,s,hg,pg,rep,hs,state,vel,field,Window_increase pb hi mv,
      Window_increase pb hi mg,(change.estimate hσ mom mc pb (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_right le (norm_nonneg _))⟩

#print axioms lattice_spec
#print axioms sampler_estimate
#print axioms budgets
#print axioms FourierData.toTube
end EMKG.Full.PositiveStep
