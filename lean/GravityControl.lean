import HamiltonianFamily
import GravitySymbol

/-! Spectral size and pairwise difference bounds for the kinetic and
mixed blocks of the actual gravitational fibre Hessian. The momentum and
gradient arguments may vary with the family index and spatial position. -/
noncomputable section
namespace EMKG.Uniform.Series
open Full Physical Full.GravitySymbol
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

def GVector (s : ℕ) {ι : Type} (δ : ι → ι → ℝ) (u : ι → Spatial → V) : Prop :=
  ∀ a, Controlled s δ (fun t x => u t x a)

structure GInput (s : ℕ) {ι : Type} (δ : ι → ι → ℝ) (u : ι → Spatial → Input) : Prop where
  fst : GVector s δ (fun t x => (u t x).1)
  snd : ∀ i, GVector s δ (fun t x => (u t x).2 i)

structure GravityFamily (s : ℕ) {ι : Type} (δ : ι → ι → ℝ) (X : ι → Spatial → V) : Prop where
  config : GVector s δ X
  inverse : ∀ i j, Controlled s δ (fun t x => Physical.inv (X t x) i j)
  volume : Controlled s δ (fun t x => vol (X t x))
  recip : Controlled s δ (fun t x => (vol (X t x))⁻¹)
  metric : ∀ t x, (q (X t x)).PosDef
  lapse : ∀ t x, 0 < N (X t x)

variable {ι : Type} {δ : ι → ι → ℝ} {s : ℕ} {X U W : ι → Spatial → V}
  {a b : ι → Spatial → Input}

theorem GravityFamily.ofJet {j : ι → Spatial → OJet}
    (h : JetFamily s δ j) (g : MetricFamily s δ j)
    (hp : ∀ t x, (q (j t x).1.1).PosDef) (hn : ∀ t x, 0 < N (j t x).1.1) :
    GravityFamily s δ (fun t x => (j t x).1.1) :=
  ⟨h.config,g.1,g.2.1,g.2.2,hp,hn⟩

theorem GVector.const (v : V) : GVector s δ (fun _ _ => v) := fun i => .const (v i)

theorem GVector.add (hu : GVector s δ U) (hw : GVector s δ W) (hs : 4 ≤ s) :
    GVector s δ (fun t x => U t x + W t x) := fun i => (hu i).add (hw i) hs

theorem GVector.sub (hu : GVector s δ U) (hw : GVector s δ W) (hs : 4 ≤ s) :
    GVector s δ (fun t x => U t x - W t x) := fun i => (hu i).sub (hw i) hs

theorem GVector.smul {f : ι → Spatial → ℝ} (hu : GVector s δ U)
    (hf : Controlled s δ f) (hs : 4 ≤ s) :
    GVector s δ (fun t x => f t x • U t x) := fun i => hf.mul (hu i) hs

theorem GVector.pair (hu : GVector s δ U) (hw : GVector s δ W) (hs : 4 ≤ s) :
    Controlled s δ (fun t x => inner ℝ (U t x) (W t x)) := by
  simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial]
  exact .sum (fun i => (hw i).mul (hu i) hs) hs

theorem GVector.of_test (h : ∀ v : V, Controlled s δ (fun t x => inner ℝ v (U t x))) :
    GVector s δ U := by
  intro i
  simpa only [EuclideanSpace.inner_single_left,conj_trivial,one_mul] using
    h (EuclideanSpace.single i 1)

theorem GVector.sum {α : Type} [Fintype α] {f : α → ι → Spatial → V}
    (h : ∀ i, GVector s δ (f i)) (hs : 4 ≤ s) :
    GVector s δ (fun t x => ∑ i, f i t x) := by
  apply of_test
  intro v
  simp only [inner_sum]
  exact .sum (fun i => (GVector.const v).pair (h i) hs) hs

theorem GInput.const (u : Input) : GInput s δ (fun _ _ => u) :=
  ⟨.const _,fun _ => .const _⟩

theorem GInput.add (ha : GInput s δ a) (hb : GInput s δ b) (hs : 4 ≤ s) :
    GInput s δ (fun t x => a t x + b t x) :=
  ⟨ha.fst.add hb.fst hs,fun i => (ha.snd i).add (hb.snd i) hs⟩

theorem GInput.momentum (hu : GVector s δ U) :
    GInput s δ (fun t x => (U t x,0)) := ⟨hu,fun _ => .const 0⟩

theorem GInput.gradient (hu : GVector s δ U) (i : I) :
    GInput s δ (fun t x => (0,Pi.single i (U t x))) := by
  refine ⟨.const 0,fun j => ?_⟩
  by_cases hj : j = i
  · subst j
    simp only [Pi.single_eq_same]
    exact hu
  · simp only [Pi.single_eq_of_ne hj]
    exact .const 0

def gravityFibre (u : Input) : Physical.Fibre := (u.1,u.2,0)

private theorem restricted_eq (κ : ℝ) (p : V) (u : Input) :
    fibreDensity κ p (gravityFibre u) =
      kinetic κ p u.1 + curvature κ p u.2 + transport p u.1 u.2 + driver κ p u.1 u.2 := by
  have hr : repair κ p 0 = 0 := by simp [repair,L,q,N,shift]
  simp only [fibreDensity,gravityFibre,gravity,hr,add_zero]

theorem GravityFamily.density (h : GravityFamily s δ X) (κ : ℝ) (hs : 4 ≤ s)
    (ha : GInput s δ a) :
    Controlled s δ (fun t x => fibreDensity κ (X t x) (gravityFibre (a t x))) := by
  simp only [restricted_eq]
  exact gravity_control (X:=X) (P:=fun t x => (a t x).1) (Y:=fun t x => (a t x).2)
    κ hs h.config ha.fst ha.snd h.inverse h.volume h.recip

theorem GravityFamily.hessian (h : GravityFamily s δ X) (κ : ℝ) (hs : 4 ≤ s)
    (ha : GInput s δ a) (hb : GInput s δ b) :
    Controlled s δ (fun t x =>
      fibreHessian κ (X t x) (gravityFibre (a t x)) (gravityFibre (b t x))) := by
  have add (u v : Input) : gravityFibre u + gravityFibre v = gravityFibre (u + v) := by
    simp [gravityFibre]
  simp_rw [hessian_polarization κ (X _ _) (h.metric _ _).det_pos (h.lapse _ _),add]
  exact ((h.density κ hs (ha.add hb hs)).sub (h.density κ hs ha) hs).sub (h.density κ hs hb) hs

theorem GravityFamily.kinetic (h : GravityFamily s δ X) (κ : ℝ) (hs : 4 ≤ s)
    (hu : GVector s δ U) :
    GVector s δ (fun t x => (coeff κ).K (X t x) (U t x)) := by
  apply GVector.of_test
  intro v
  simp only [coeff,inner_block]
  exact h.hessian κ hs (GInput.momentum (.const v)) (GInput.momentum hu)

theorem GravityFamily.mixed (h : GravityFamily s δ X) (κ : ℝ) (hs : 4 ≤ s)
    (hu : GVector s δ U) (i : I) :
    GVector s δ (fun t x => (coeff κ).M i (X t x) (U t x)) := by
  apply GVector.of_test
  intro v
  simp only [coeff,inner_block]
  exact h.hessian κ hs (GInput.momentum (.const v)) (GInput.gradient hu i)

theorem GravityFamily.curvature (h : GravityFamily s δ X) (κ : ℝ) (hs : 4 ≤ s)
    (hu : GVector s δ U) (i j : I) :
    GVector s δ (fun t x => (coeff κ).B i j (X t x) (U t x)) := by
  apply GVector.of_test
  intro v
  simp only [coeff,inner_block]
  exact h.hessian κ hs (GInput.gradient (.const v) i) (GInput.gradient hu j)

#print axioms GravityFamily.hessian
#print axioms GravityFamily.kinetic
#print axioms GravityFamily.mixed
#print axioms GravityFamily.curvature
end EMKG.Uniform.Series
