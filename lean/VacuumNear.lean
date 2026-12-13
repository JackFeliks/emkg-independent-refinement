import DirectLimit

/-! A positive spectral radius about a safe flat configuration.
The radius is uniform in the time slab and in all other physical fields. -/
noncomputable section
namespace EMKG.Full.Length
open Filter Set PositiveStep EMKG.Uniform EMKG.Uniform.Series EMKG.Uniform.Torus
open scoped Topology
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192

private theorem spectral_window (G : ℝ) :
    ∀ᶠ R : ℝ in 𝓝 0, G * (6*tripleR G R) < 1/2 := by
  have hc : ContinuousAt (fun R : ℝ => G * (6*tripleR G R)) 0 := by
    unfold tripleR radius
    fun_prop
  exact hc.eventually_lt continuousAt_const (by norm_num [tripleR, radius])

theorem near_radius (s : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧
      gain lattice (s+1) * (6*tripleR (gain lattice (s+1)) R) < 1/2 ∧
      gain lattice (s+2) * (6*tripleR (gain lattice (s+2)) R) < 1/2 ∧
      (10*lattice)*R < ε := by
  have g : ∀ᶠ R : ℝ in 𝓝 0, (10*lattice)*R < ε := by
    have hc : ContinuousAt (fun R : ℝ => (10*lattice)*R) 0 := by fun_prop
    exact hc.eventually_lt continuousAt_const (by simpa using he)
  have h := (spectral_window (gain lattice (s+1))).and
    ((spectral_window (gain lattice (s+2))).and g)
  have pos : ∀ᶠ R : ℝ in 𝓝[>] 0, 0 < R := self_mem_nhdsWithin
  exact (pos.and (h.filter_mono nhdsWithin_le_nhds)).exists

theorem flat_spectrum (f : Fields) (center : Physical.V) (conf : ∀ z, f.X z = center) (t : ℝ) :
    Family.gravitySpectrum center (fun x => GravityEquation.state f (t,x)) = 0 := by
  funext n i
  simp [Family.gravitySpectrum,GravityEquation.rebuild_state,fieldJet,conf,sourceCoeff,
    UnitAddTorus.mFourierCoeff]

theorem flat_near (s : ℕ) (T : ℝ) (f : Fields) (center : Physical.V)
    (flat : Physical.q center = 1) (unit : Physical.N center = 1)
    (safe : ∃ ε : ℝ, 0 < ε ∧ ∀ X, ‖X-center‖ ≤ ε →
      (Physical.q X).PosDef ∧ 0 < Physical.N X ∧ Timelike X)
    (conf : ∀ z, f.X z = center) :
    Nonempty (Family.NearFlat s T f) := by
  obtain ⟨ε,he,good⟩ := safe
  obtain ⟨R,hR,low,high,small⟩ := near_radius s ε he
  refine ⟨⟨center,flat,unit,0,R,le_rfl,hR,low,high,?_,
    fun X hx => good X (hx.trans small.le)⟩⟩
  intro t _
  rw [flat_spectrum f center conf t]
  exact cap_zero _

#print axioms near_radius
#print axioms flat_spectrum
#print axioms flat_near
end EMKG.Full.Length
