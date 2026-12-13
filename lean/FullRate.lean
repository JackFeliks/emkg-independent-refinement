import Full

/-! Full phase-space consequences of the canonical equations. The
reference curve can fail to solve the equations. Its residual is d-b.
A bound on its observed velocity suffices, even if the numerical solution
has a large derivative. -/
noncomputable section
namespace EMKG.Full
open Physical Relative Repair.Midpoint.Gauge
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 300000
variable {ι : Type*} [Fintype ι] {T : Shifts ι} {h κ e μ : ℝ}

/-- Test the full equations on all matter directions. -/
theorem matter_canonical {y a : Phase ι} (ha : Canonical (H T h κ e μ) omega y a) :
    CanonicalAt (hamiltonian T h e (background T h κ μ y.1)) y.2 a.2 := by
  let G := hamiltonian T h e (background T h κ μ y.1)
  have hg := (differentiableHamiltonian T h e (background T h κ μ y.1) y.2).hasFDerivAt
  refine ⟨_, 1, one_ne_zero, hg, ?_⟩
  intro w
  have hw : HasDerivAt (fun s : ℝ => y.2 + s • w) w 0 := by
    simpa using! (((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add y.2)
  have h₁ : HasDerivAt (fun s : ℝ => G (y.2 + s • w)) (fderiv ℝ G y.2 w) 0 :=
    hg.comp_hasDerivAt_of_eq 0 hw (by simp)
  have h₂ : HasDerivAt (fun s : ℝ => G (y.2 + s • w)) (pairing a.2 w) 0 := by
    simpa [H, G, omega] using! ha (0,w)
  rw [one_mul]
  exact h₁.unique h₂

theorem gauss {y a : Phase ι} (hc : ForwardCommutes T) (hh : h ≠ 0)
    (ha : Canonical (H T h κ e μ) omega y a) (x : ι) :
    rate T h e y.2 a.2 x = 0 :=
  gaugeTangency T h e _ y.2 a.2 (matter_canonical ha) (repairedInvariant T hc h e hh _ _) x

def Bregman (T : Shifts ι) (h κ e μ : ℝ) :=
  relative (density κ e μ) (base h) (J T h)

def defectSq (T : Shifts ι) (h : ℝ) := mass (J T h)

/-- The same C works for all finite grids, all mesh sizes and all
trajectories in one prescribed compact convex set of local jets. -/
theorem uniform_nonlinear (κ e μ : ℝ) (he : e ≠ 0) (S : Set Jet)
    (hc : IsCompact S) (hv : Convex ℝ S) (hs : ∀ j ∈ S, Domain j) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {G : Type} [Fintype G] (T : Shifts G) (h : ℝ), h ≠ 0 →
    ∀ (u v : ℝ → Phase G) (t : ℝ) (a b d : Phase G) (B : ℝ),
      HasDerivAt u a t → HasDerivAt v d t →
      (∀ i, slots (base h) (J T h) (u t) i ∈ S) →
      (∀ i, slots (base h) (J T h) (v t) i ∈ S) →
      Canonical (H T h κ e μ) omega (u t) a →
      Canonical (H T h κ e μ) omega (v t) b →
      (∀ i, ‖J T h i d‖ ≤ B) →
      HasDerivAt (fun s => H T h κ e μ (u s)) 0 t ∧
      |Bregman T h κ e μ (u t) (v t)| ≤ C * defectSq T h (u t-v t) ∧
      ∃ p : ℝ, HasDerivAt (fun s => Bregman T h κ e μ (u s) (v s)) p t ∧
        |p| ≤ C * ((B+1)*defectSq T h (u t-v t) + defectSq T h (d-b)) := by
  obtain ⟨C, ctrl⟩ := uniform_control κ e μ S hc hv hs
  refine ⟨C, ctrl.nonneg, ?_⟩
  intro G _ T h hh u v t a b d B hu hd hx hy ha hb hB
  rw [H_eq T h κ e μ hh he] at ha hb ⊢
  exact ⟨conserved _ _ _ hu ctrl hx ha skew, size_bound _ _ _ ctrl hx hy,
    _, relative_d _ _ _ hu hd ctrl hx hy ha hb skew, power_bound _ _ _ ctrl hx hy hB⟩

end EMKG.Full
