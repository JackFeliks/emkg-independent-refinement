import SourceCost
import DifferenceCost
import PositiveRate

/-! No assumed source or differential energy bound. The numerical and
reference paths supply their actual observations. At order zero the
positive gravitational energy is controlled by the full observation
error and the reference defect in the reduced equations. -/
noncomputable section
namespace EMKG.Full
open Relative Repair.JetVariation Repair.Wave
open Repair.Midpoint.Gauge (Shifts)
open Physical (coeff wave q N)
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

variable {G : Type} (T : Shifts G) (h κ e μ : ℝ)
  (u v : ℝ → Phase G) (g : ℝ → Fin 10 → State G)

def readout (t : ℝ) (k : Fin 10) :=
  waveState T (2*h)⁻¹ (coeff κ) (wave κ) (config v) (moment v) (EuclideanSpace.proj k) t
def speed (t : ℝ) := metricField (wave κ) (config v t)
def drift (t : ℝ) := shiftField (wave κ) (config v t)
def residualSq [Fintype G] (t : ℝ) :=
  ∑ k, normSq (difference (g t k) (rawSource T h κ e μ (v t) k))

def Inside [Fintype G] (U : Region) (y : Phase G) :=
  ∀ x, slots (base h) (J T h) y x ∈ U.S

def Reference (L t : ℝ) : Prop :=
  ReferenceBounds T (2*h)⁻¹ (readout T h κ v t) L ∧
  ∀ k, EvolutionAt (fun s => readout T h κ v s k)
    (rhs T (2*h)⁻¹ (speed κ v t) (drift κ v t) (readout T h κ v t k) (g t k)) t

theorem tube_of_inside [Fintype G] (U : Region) (t : ℝ) (hu : Inside T h U (u t)) :
    Tube T h u U.chart U.R t := by
  let d (x : G) : Sample U := {
    G := G, T := T, h := h, x := x, y := fun _ => u t
    mem := fun _ => hu }
  exact ⟨fun x => (d x).within true x, fun x => (d x).pSize true x,
    fun x => (d x).ySize true x, fun x => (d x).zSize true x⟩

theorem full_forcing (U : Region) (κ e μ L : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {G : Type} [Fintype G] (T : Shifts G) (h : ℝ)
      (u v : ℝ → Phase G) (g : ℝ → Fin 10 → State G) (t : ℝ),
      Inside T h U (u t) → Inside T h U (v t) →
      ReferenceBounds T (2*h)⁻¹ (readout T h κ v t) L →
      (∑ k, normSq (forcing T h κ e μ u (readout T h κ v) g (speed κ v) (drift κ v) t k)) ≤
        C * defectSq T h (u t-v t) + 4 * residualSq T h κ e μ v g t := by
  obtain ⟨A,hA,hsource⟩ := uniform_source U κ e μ
  obtain ⟨B,hB⟩ := Physical.wave_chart_control κ U.chart U.compact U.convex
    (fun X hX => (U.good X hX).1)
  refine ⟨5580 * (B*L)^2 + 4*A, by positivity, ?_⟩
  intro G _ T h u v g t hu hv hr
  have bx := tube_of_inside T h u U t hu
  have by' := tube_of_inside T h v U t hv
  have pp (i : (I × I) ⊕ I) (x : G) :
      |Physical.waveEntries κ i (config u t x) - Physical.waveEntries κ i (config v t x)| ≤
        B * localError T h (u t) (v t) x :=
    (hB.difference i _ (bx.chart x) _ (by'.chart x)).trans
      (mul_le_mul_of_nonneg_left (X_le_local _ _ _ _ _) (zero_le_one.trans hB.one))
  have hh := differenceSource_residual_cost T (2*h)⁻¹ (speed κ u t) (speed κ v t)
    (drift κ u t) (drift κ v t) (readout T h κ v t) (rawSource T h κ e μ (u t))
    (g t) (rawSource T h κ e μ (v t)) (localError T h (u t) (v t))
    (fun i j x => pp (.inl (i,j)) x) (fun i x => pp (.inr i) x) hr
  refine hh.trans ?_
  rw [add_mul, mul_assoc 4 A]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hsource T h _ _ hu hv)
    (by norm_num))) le_rfl

def gravitySq [Fintype G] (t : ℝ) :=
  ∑ k, normSq (error T h κ u (readout T h κ v) t k)

def positive [Fintype G] (t : ℝ) :=
  totalEnergy (fun _ => 1) (speed κ u t) (error T h κ u (readout T h κ v) t)

theorem nonlinear_energy (U : Region) (κ e μ L : ℝ)
    (hp : ∀ X ∈ U.chart, (q X).PosDef)
    (symbols : ∀ X ∈ U.chart, Match (coeff κ) (wave κ) X) :
    ∃ K C : ℝ, 1 ≤ K ∧ 0 ≤ C ∧
      ∀ {G : Type} [Fintype G] (T : Shifts G) (h : ℝ) (u v : ℝ → Phase G)
        (g : ℝ → Fin 10 → State G) (t : ℝ),
        h ≠ 0 → e ≠ 0 → Commuting T → OnShell T h κ e μ u t →
        Inside T h U (u t) → Inside T h U (v t) → Reference T h κ v g L t →
        DifferentiableAt ℝ (positive T h κ u v) t ∧
        deriv (positive T h κ u v) t ≤ 164 * K *
          (gravitySq T h κ u v t +
            (C * defectSq T h (u t-v t) + 4 * residualSq T h κ e μ v g t)) := by
  obtain ⟨K,hK,rate⟩ := physical_rate κ U.chart U.R U.compact U.convex hp
    (fun X hX => (U.good X hX).2) symbols
  obtain ⟨C,hC,hf⟩ := full_forcing U κ e μ L
  refine ⟨K,C,hK,hC,?_⟩
  intro G _ T h u v g t hh he ht ha hu hv hr
  exact rate T h e μ u (readout T h κ v) g (speed κ v) (drift κ v) t _ hh he ht ha
    (tube_of_inside T h u U t hu) hr.2 (hf T h u v g t hu hv hr.1)

#print axioms full_forcing
#print axioms nonlinear_energy
end EMKG.Full
