import GravityControl

/-! Spectral estimates for the physical change of variables, energy
and symmetrized flux. Exact cancellation of change and restore in the
flux avoids imposing a reciprocal lapse estimate. -/
noncomputable section
namespace EMKG.Uniform.Series
open Full Physical Full.GravitySymbol
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

variable {ι : Type} {δ : ι → ι → ℝ} {s : ℕ} {X U W : ι → Spatial → V}
  {a b : ι → Spatial → Input} {j : ι → Spatial → OJet}

theorem GravityFamily.mixedAdjoint (h : GravityFamily s δ X) (κ : ℝ) (hs : 4 ≤ s)
    (hu : GVector s δ U) (i : I) :
    GVector s δ (fun t x =>
      ContinuousLinearMap.adjoint ((coeff κ).M i (X t x)) (U t x)) := by
  apply GVector.of_test
  intro v
  simp only [real_inner_comm _ v,ContinuousLinearMap.adjoint_inner_left,coeff,inner_block]
  exact h.hessian κ hs (GInput.momentum hu) (GInput.gradient (.const v) i)

theorem GravityFamily.gauge (h : GravityFamily s δ X) (κ : ℝ) (hs : 4 ≤ s)
    (hu : GVector s δ U) (i : I) :
    GVector s δ (fun t x => (wave κ).A i (X t x) (U t x)) :=
  (h.mixed κ hs hu i).sub (hu.smul (shift_control (X:=X) h.config i) hs) hs

theorem GravityFamily.gaugeSum (h : GravityFamily s δ X) (κ : ℝ) (hs : 4 ≤ s)
    (ha : GInput s δ a) :
    GVector s δ (fun t x => gaugeTerm κ (X t x,a t x)) :=
  GVector.sum (fun i => h.gauge κ hs (ha.snd i) i) hs

theorem GravityFamily.change (h : GravityFamily s δ X) (κ : ℝ) (hs : 4 ≤ s)
    (ha : GInput s δ a) :
    GInput s δ (fun t x => GravitySymbol.change κ (X t x) (a t x)) :=
  ⟨(h.kinetic κ hs ha.fst).add (h.gaugeSum κ hs ha) hs,ha.snd⟩

theorem GravityFamily.speed (h : GravityFamily s δ X) (κ : ℝ) (hs : 4 ≤ s) (i k : I) :
    Controlled s δ (fun t x => (wave κ).c i k (X t x)) :=
  ((N_control (X:=X) h.config).pow 2 hs).mul (h.inverse i k) hs

theorem GravityFamily.energy (h : GravityFamily s δ X) (κ : ℝ) (hs : 4 ≤ s)
    (ha : GInput s δ a) (hb : GInput s δ b) :
    Controlled s δ (fun t x => GravitySymbol.energy κ (X t x) (a t x) (b t x)) :=
  (ha.fst.pair hb.fst hs).add (Controlled.sum (fun i => Controlled.sum (fun k =>
    (h.speed κ hs i k).mul ((ha.snd i).pair (hb.snd k) hs) hs) hs) hs) hs

theorem GravityFamily.symmetrizer (h : GravityFamily s δ X) (κ : ℝ) (hs : 4 ≤ s)
    (ha : GInput s δ a) (hb : GInput s δ b) :
    Controlled s δ (fun t x => GravitySymbol.symmetrizer κ (X t x) (a t x) (b t x)) :=
  h.energy κ hs (h.change κ hs ha) (h.change κ hs hb)

theorem GravityFamily.ray (h : GravityFamily s δ X) (κ : ℝ) (hs : 4 ≤ s)
    (ξ : I → ℝ) (ha : GInput s δ a) :
    GInput s δ (fun t x => GravitySymbol.ray κ (X t x) ξ (a t x)) := by
  have adv : Controlled s δ (fun t x => advection κ (X t x) ξ) :=
    .sum (fun i => (shift_control (X:=X) h.config i).mul (.const (ξ i)) hs) hs
  have div : GVector s δ (fun t x => GravitySymbol.divergence κ (X t x) ξ (a t x).2) :=
    .sum (fun i => GVector.sum (fun k =>
      ((ha.snd k).smul (.const (ξ i)) hs).smul (h.speed κ hs i k) hs) hs) hs
  exact ⟨(ha.fst.smul adv hs).add div hs,fun i =>
    (ha.fst.smul (.const (ξ i)) hs).add ((ha.snd i).smul adv hs) hs⟩

theorem GravityFamily.flux (h : GravityFamily s δ X) {κ : ℝ} (hκ : κ ≠ 0) (hs : 4 ≤ s)
    (ξ : I → ℝ) (ha : GInput s δ a) (hb : GInput s δ b) :
    Controlled s δ (fun t x => GravitySymbol.symmetrizer κ (X t x) (a t x)
      (GravitySymbol.principal κ (X t x) ξ (b t x))) := by
  simp_rw [GravitySymbol.symmetrizer,GravitySymbol.principal,
    change_restore κ (X _ _) hκ (h.metric _ _) (h.lapse _ _)]
  exact h.energy κ hs (h.change κ hs ha) (h.ray κ hs ξ (h.change κ hs hb))

theorem gravity_symmetrizer_control (κ : ℝ) (hs : 4 ≤ s) (h : JetFamily s δ j)
    (g : MetricFamily s δ j) (hp : ∀ t x, (q (j t x).1.1).PosDef)
    (hn : ∀ t x, 0 < N (j t x).1.1) (u v : Input) :
    Controlled s δ (fun t x => GravitySymbol.symmetrizer κ (j t x).1.1 u v) :=
  (GravityFamily.ofJet h g hp hn).symmetrizer κ hs (.const u) (.const v)

theorem gravity_flux_control {κ : ℝ} (hκ : κ ≠ 0) (hs : 4 ≤ s) (h : JetFamily s δ j)
    (g : MetricFamily s δ j) (hp : ∀ t x, (q (j t x).1.1).PosDef)
    (hn : ∀ t x, 0 < N (j t x).1.1) (ξ : I → ℝ) (u v : Input) :
    Controlled s δ (fun t x => GravitySymbol.symmetrizer κ (j t x).1.1 u
      (GravitySymbol.principal κ (j t x).1.1 ξ v)) :=
  (GravityFamily.ofJet h g hp hn).flux hκ hs ξ (.const u) (.const v)

#print axioms GravityFamily.mixedAdjoint
#print axioms GravityFamily.change
#print axioms GravityFamily.ray
#print axioms GravityFamily.symmetrizer
#print axioms GravityFamily.flux
#print axioms gravity_symmetrizer_control
#print axioms gravity_flux_control
end EMKG.Uniform.Series
