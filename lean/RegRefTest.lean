import RegLow

/-! A differentiated spatial test. The additional Fourier accuracy is
obtained by increasing the independent auxiliary cutoff m. -/
noncomputable section
namespace EMKG.Full.PositiveStep
open Set Relative TimeRef Repair.JetVariation
open Repair.ProductWords (axis)
open EMKG.Uniform.Torus
open CoupledSymbol (State)
open scoped Real
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192

variable {α : Type} [Fintype α]
open Family

def CubicTest {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (κ e μ P : ℝ) (S : E →ₗ[ℝ] Phase (Grid n)) (F : E → E) (w : E) : Prop :=
  ∃ a : Phase (Grid n), Canonical (H (moves n) (spacing n) κ e μ) omega (S w) a ∧
    ∀ l x, ‖J (moves n) (spacing n) x
      (Selector.translate (axis (n+1) l) (S (F w)-a) - (S (F w)-a))‖ ≤ P*(spacing n)^3

theorem cubic_test (b : Module.Basis α ℝ State) (κ e μ t P G Q : ℝ)
    (s n m : ℕ) (w : SpaceN α m) (hκ : κ ≠ 0) (he : e ≠ 0)
    (hP : 0 ≤ P) (hG : 0 ≤ G) (hQ : 0 ≤ Q)
    (ht : 0 ≤ t) (hh : spacing n ≤ 1) (cut : (m:ℝ)⁻¹ ≤ (spacing n)^3)
    (hw : w ∈ derivativeSpace b m)
    (hp : ∀ x, (Physical.q (trial b (s+2) w x).1.1).PosDef)
    (hn : ∀ x, 0 < Physical.N (trial b (s+2) w x).1.1)
    (length : ResidualBound κ e μ t P (GravityEquation.fields (freeze (poly b (s+2) w))))
    (edge : Length.edgeLength κ e μ t G (GravityEquation.fields (freeze (poly b (s+2) w))))
    (tail : ∀ i, observedTail b n m (spatialRhs κ e μ (poly b (s+2) w)) i ≤ Q*(m:ℝ)⁻¹) :
    CubicTest n κ e μ (2*Q+2*(P+G)) (samplePoly b (s+2) n) (flow b κ e μ (s+2)) w := by
  let g := GravityEquation.fields (freeze (poly b (s+2) w))
  let v := sliceSampler n (GravityEquation.canonical ∘ spatialRhs κ e μ (poly b (s+2) w))
  let d := samplePoly b (s+2) n (flow b κ e μ (s+2) w)
  obtain ⟨hg,pg,eq,vel⟩ := poly_samples b κ e μ (s+2) n hκ hw hp hn
  obtain ⟨a,can,bd⟩ := split_edge_residual κ e μ t P G he hP hG g hg pg
    length n 0 hh ⟨le_rfl,ht⟩ (edge n hh)
  have err (i : Grid n) : ‖J (moves n) (spacing n) i (d-v)‖ ≤ Q*(spacing n)^3 := by
    unfold d
    rw [flow_project b κ e μ (s+2) hw hp hn,sample_project]
    exact (tail i).trans (mul_le_mul_of_nonneg_left cut hQ)
  refine ⟨a,by rw [eq]; exact can,?_⟩
  intro i x
  let T := Selector.translate (axis (n+1) i)
  have hc := bd i x
  unfold g at hc
  rw [← vel] at hc
  have ec : ‖J (moves n) (spacing n) x (T (d-v) - (d-v))‖ ≤ 2*Q*(spacing n)^3 := by
    unfold T
    rw [map_sub,Selector.translate_J]
    exact (norm_sub_le _ _).trans ((add_le_add (err _) (err _)).trans_eq (by ring))
  have alg : T (d-a) - (d-a) = (T (d-v) - (d-v)) + (T (v-a) - (v-a)) := by
    simp only [map_sub]
    abel
  change ‖J (moves n) (spacing n) x (T (d-a) - (d-a))‖ ≤ _
  rw [alg,map_add]
  exact (norm_add_le _ _).trans ((add_le_add ec hc).trans_eq (by ring))

theorem near_flat_edge_length (b : Module.Basis α ℝ State) (s : ℕ) (κ e μ t : ℝ)
    (hκ : κ ≠ 0) (ord : 4 ≤ s) (f : Fields) (hf : RegularFields f) (pf : PeriodicFields f)
    (law : ContinuumLaw κ e μ t f) (a : Family.NearFlat s t f) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ R : ℝ, 0 ≤ R → ∃ δ : ℝ, 0 < δ ∧
      ∀ (N : ℕ) (k : ℝ), 0 < k → k ≤ δ → (N:ℝ)*k ≤ t →
      ∀ m : ℕ, 0 < m → (m:ℝ)⁻¹ ≤ k^2 → ∀ w, Reached b s κ e μ f R k N m w →
      Length.edgeLength κ e μ t P (GravityEquation.fields (freeze (poly b (s+2) w))) := by
  obtain ⟨D,W,d,_,kw,r,ρ,_,_,hr,hρ,_,_,ref⟩ := a.reference b ord hf pf hκ law
  obtain ⟨P,hP,uniform⟩ := Length.stage_edge_length b s ord κ e μ t d kw
  refine ⟨P,hP,?_⟩
  intro R hR
  obtain ⟨δ,hδ,small⟩ := close_window hR hr
  refine ⟨δ,hδ,?_⟩
  intro N k hk sk time m hm kt w stage
  have pm : 0 < (m:ℝ) := by exact_mod_cast hm
  obtain ⟨x,_,_,valid,close,i,hi,rfl⟩ := stage
  have near := (avg_near_path hi close).trans (small k hk sk)
  refine uniform m _ (valid.2 i hi).1 ?_ ?_
  · simpa only [add_sub_cancel] using (ref pm hk time kt).strong i hi _ near
  · exact (ref pm hk time kt).weak i hi _ near _ (by
      rw [add_sub_cancel,sub_self,map_zero,norm_zero]
      exact hρ.le)

#print axioms cubic_test
#print axioms near_flat_edge_length
end EMKG.Full.PositiveStep
