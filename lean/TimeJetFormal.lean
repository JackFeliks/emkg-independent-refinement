import TimeJetFlow
import TimeJetCorrection
import TimeJetRegular
import TimeJetTaylor

/-! Recursion for the full canonical Hamiltonian. At each finite order
there exists a smooth realization. The dependence on the chosen extension
disappears from the coefficients determined so far. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Set Filter Physical
open scoped ContDiff Topology
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000

def SolvesTo (κ e μ : ℝ) (n : ℕ) (f : Fields) : Prop :=
  Contact n (dt (fieldValue f)) (flow κ e μ f)

structure Approx (κ e μ : ℝ) (b : Fields) (n : ℕ) (f : Fields) : Prop where
  regular : RegularFields f
  periodic : PeriodicFields f
  good : ∀ z, f.X z ∈ admissibleConfigs
  initial : SliceEq f b
  solves : SolvesTo κ e μ n f

variable {κ e μ T : ℝ} {n : ℕ} {f g b : Fields}

theorem correct (p : Approx κ e μ b n f) :
    ∃ g, Approx κ e μ b (n+1) g ∧ Contact (n+1) (fieldValue g) (fieldValue f) := by
  let v := C n (fieldValue f) (flow κ e μ f)
  have hf := field_smooth p.regular
  have hF := flow_smooth κ e μ p.regular
  obtain ⟨A,B⟩ := correction_contact hf hF p.solves
  have per : FieldPeriodic v := by
    have H := timeField_periodic f p.regular p.periodic
    have K : FieldPeriodic (flow κ e μ f) := euler_periodic
      (continuumFlux_smooth κ e μ f p.regular)
      (continuumFlux_periodic κ e μ f p.regular p.periodic)
    intro t x y h
    simp only [v,C,dt_field p.regular,field_periodic p.periodic t x y h,H t x y h,K t x y h]
  have adm (x : Spatial) : (v (0,x)).1.1 ∈ admissibleConfigs := by
    unfold v
    rw [A.start]
    exact p.good _
  obtain ⟨g,hg,hp,ha,h⟩ := regularize v (smooth_C n hf hF) per adm
  have ag := (h (n+1)).trans A
  exact ⟨g,⟨hg,hp,ha,fun x => (ag.start x).trans (p.initial x),
    ((h (n+2)).dt_eq.trans B).trans (ag.symm.hamiltonian κ e μ p.regular hg)⟩,ag⟩

theorem formal_existence (κ e μ : ℝ) (b : Fields) (hb : RegularFields b)
    (hp : PeriodicFields b) (ha : ∀ x : Spatial, b.X (0,x) ∈ admissibleConfigs)
    (n : ℕ) : ∃ f, Approx κ e μ b n f := by
  induction n with
  | zero =>
    obtain ⟨f,hf,pp,hg,h⟩ :=
      regularize (fieldValue b) (field_smooth hb) (field_periodic hp) ha
    exact ⟨f,hf,pp,hg,(h 1).start,fun k hk => (Nat.not_lt_zero k hk).elim⟩
  | succ n ih =>
    obtain ⟨f,p⟩ := ih
    obtain ⟨g,q,_⟩ := correct p
    exact ⟨g,q⟩

theorem formal_unique (hf : RegularFields f) (hg : RegularFields g)
    (eq : SliceEq f g) (F : SolvesTo κ e μ n f) (G : SolvesTo κ e μ n g) :
    Contact (n+1) (fieldValue f) (fieldValue g) := by
  induction n with
  | zero =>
    intro k hk x
    have E : k = 0 := by omega
    subst k
    exact eq x
  | succ n ih =>
    unfold SolvesTo at F G
    have P := ih F.down G.down
    exact (F.trans ((P.hamiltonian κ e μ hf hg).trans G.symm)).extend eq

theorem Approx.transfer (p : Approx κ e μ b n f) (hg : RegularFields g)
    (hp : PeriodicFields g) (ha : ∀ z, g.X z ∈ admissibleConfigs)
    (h : Contact (n+1) (fieldValue g) (fieldValue f)) : Approx κ e μ b n g :=
  ⟨hg,hp,ha,fun x => (h.start x).trans (p.initial x),
    (h.dt_eq.trans p.solves).trans (h.down.symm.hamiltonian κ e μ p.regular hg)⟩

theorem Approx.residual (p : Approx κ e μ b n f) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ cube, ‖continuumResidual κ e μ f (t,x)‖ ≤ A*t^n := by
  have H := contact_bound (smooth_dt (field_smooth p.regular)) (flow_smooth κ e μ p.regular) p.solves
  rw [dt_field p.regular] at H
  exact H

theorem Approx.variation (p : Approx κ e μ b (n+1) f) :
    ∀ u : Fields, ContDiff ℝ ∞ (fieldValue u) → PeriodicFields u →
    HasDerivAt (fun r : ℝ => continuumH κ e μ (perturb f u r) 0)
      (spatialIntegral (fun z => pointOmega (timeField f z) (fieldValue u z)) 0) 0 := by
  have J : Contact (n+1) (dt (fieldValue f)) (flow κ e μ f) := p.solves
  rw [dt_field p.regular] at J
  intro u hu pu
  simpa only [spatialIntegral,J.start,flow] using
    continuum_euler_variation κ e μ _ p.regular p.periodic u hu pu 0

#print axioms formal_existence
#print axioms formal_unique
end EMKG.Full.Geometry.Charged.Jets
