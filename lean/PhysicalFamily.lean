import CoupledCoefficients
import GravityPositive
import TorusFrame
import TorusSource
import CanonicalStage

/-! A single basis, one family of jets and one set of constants
for the entire linearized system and its nonlinear forcing. -/
noncomputable section
namespace EMKG.Uniform.Torus
open Projection MeasureTheory Full Full.CoupledSymbol Series
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192
variable {α ι : Type} [Fintype α] {s : ℕ} {C A : ℝ} {δ : ι → ι → ℝ}
  {j : ι → Spatial → OJet}

open Physical (I V q N)
open Variation (Chart)
open GravityEquation (coupledSource)

theorem from_raw {r D : ℝ} (g : GravityRaw s δ (fun t x => (j t x).1.1) C r D)
    (p : ∀ i, Controlled s δ (fun t x => (j t x).1.2.1 i))
    (y : ∀ i k, Controlled s δ (fun t x => (j t x).1.2.2.1 i k))
    (a : MatterFamily s δ j) : Chart s δ j :=
  ⟨g.order,⟨g.config,p,y,a⟩,g.metric,g.positive_metric,g.positive_lapse,g.recip⟩

abbrev MatrixSeq (α : Type) := α → α → Freq → ℂ

structure Family (s : ℕ) {ι : Type} (δ : ι → ι → ℝ) (j : ι → Spatial → OJet)
    (κ e m : ℝ) {α : Type} [Fintype α] (b : Module.Basis α ℝ State) (A : ℝ) where
  chart : Chart s δ j
  hA : 0 ≤ A
  metric : ι → MatrixSeq α
  field : ι → I → MatrixSeq α
  force : ι → Freq → Fibre α
  hm : ∀ t, Realizes s (fun i k x => S κ e m (j t x) (b i) (b k)) (metric t) A
  hf : ∀ t l, Realizes s (fun i k x =>
    b.coord i (BLinear κ e m (j t x) (MatterSymbol.axis l) (b k))) (field t l) A
  hr : ∀ t, Cap s (force t) A
  src : ∀ t i x, synth (fun n => force t n i) x = b.coord i (coupledSource κ e m (j t x))
  dm : ∀ t u, Cap s (op (metric t)-op (metric u)) (A*δ t u)
  df : ∀ t u l, Cap s (op (field t l)-op (field u l)) (A*δ t u)
  dr : ∀ t u, Cap s (force t-force u) (A*δ t u)

theorem construct (h : Chart s δ j) (hn : ∀ t u, 0 ≤ δ t u) (κ e m : ℝ)
    (b : Module.Basis α ℝ State) : ∃ A, Nonempty (Family s δ j κ e m b A) := by
  obtain ⟨M,D,hM,hD,a,ha,da⟩ := coherent_spectrum
    (f:=fun i k t x => S κ e m (j t x) (b i) (b k)) h.hs
    (fun i k => h.metric κ e m (b i) (b k))
  have fields (l : I) := coherent_spectrum (f:=fun i k t x =>
    b.coord i (BLinear κ e m (j t x) (MatterSymbol.axis l) (b k))) h.hs
    (fun i k => h.field κ e m (MatterSymbol.axis l) (b k) (b.coord i))
  choose P Q hP hQ c hc dc using fields
  obtain ⟨R,T,hR,hT,d,hd,dd,re⟩ := source_spectrum
    (f:=fun i t x => b.coord i (coupledSource κ e m (j t x))) h.hs
    (fun i => h.sourceC κ e m (b.coord i))
  let A := max (max (max M D) (max R T)) (max (∑ i, P i) (∑ i, Q i))
  have eM : M ≤ A := le_max_of_le_left (le_max_of_le_left (le_max_left _ _))
  have eD : D ≤ A := le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
  have eR : R ≤ A := le_max_of_le_left (le_max_of_le_right (le_max_left _ _))
  have eT : T ≤ A := le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
  have eP (i) : P i ≤ A := le_max_of_le_right (le_max_of_le_left
    (Finset.single_le_sum (fun k _ => hP k) (Finset.mem_univ i)))
  have eQ (i) : Q i ≤ A := le_max_of_le_right (le_max_of_le_right
    (Finset.single_le_sum (fun k _ => hQ k) (Finset.mem_univ i)))
  exact ⟨A,⟨h,hM.trans eM,a,fun t l => c l t,d,
    fun t => ⟨(ha t).1.mono eM,(ha t).2⟩,
    fun t l => ⟨(hc l t).1.mono (eP l),(hc l t).2⟩,fun t => (hd t).mono eR,re,
    fun t u => (da t u).mono (mul_le_mul_of_nonneg_right eD (hn t u)),
    fun t u l => (dc l t u).mono (mul_le_mul_of_nonneg_right (eQ l) (hn t u)),
    fun t u => (dd t u).mono (mul_le_mul_of_nonneg_right eT (hn t u))⟩⟩

#print axioms from_raw
#print axioms construct
end EMKG.Uniform.Torus
