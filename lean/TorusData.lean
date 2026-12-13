import TorusEMKG

/-! Initial data are functions of space alone. A constant extension is
used for the existing constraint definitions, all of which use spatial jets. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Cauchy
open Set Filter
open scoped ContDiff Topology Real
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 24576
open Physical ADM ADM.Bridge SmoothLimit ConstraintContact
variable {κ e μ T : ℝ} {b f : Fields}

variable {d : Spatial → CanonicalPoint}

def initial (d : Spatial → CanonicalPoint) : Fields :=
  ⟨fun z => (d z.2).1.1,fun z => (d z.2).1.2,fun i z => (d z.2).2.1.1 i,
    fun z => (d z.2).2.1.2,fun i z => (d z.2).2.2.1 i,fun z => (d z.2).2.2.2⟩

theorem initial_value (d : Spatial → CanonicalPoint) (z : SpaceTime) :
    fieldValue (initial d) z = d z.2 := rfl

theorem initial_regular (hd : ContDiff ℝ ∞ d) (ha : ∀ x, (d x).1.1 ∈ admissibleConfigs) :
    RegularFields (initial d) := by
  have E : ContDiff ℝ ∞ (fun z : SpaceTime => d z.2) := hd.comp contDiff_snd
  exact ⟨E.fst.fst,E.fst.snd,contDiff_pi.mp E.snd.fst.fst,E.snd.fst.snd,
    contDiff_pi.mp E.snd.snd.fst,E.snd.snd.snd,fun z => (ha z.2).1.det_pos,
    fun z => (ha z.2).2.1⟩

theorem initial_periodic (hp : FieldPeriodic (fun z => d z.2)) :
    PeriodicFields (initial d) := by
  have F (x y : Spatial) (h : ∀ j, ∃ k : ℤ, x j = y j + (k:ℝ)*(2*π)) :
      d x = d y := hp 0 x y h
  constructor <;> simp only [initial,FieldPeriodic] <;> intros <;> simp only [F _ _ (by assumption)]

def Constrained (κ e μ : ℝ) (d : Spatial → CanonicalPoint) : Prop :=
  ∀ x : Spatial, gravityZero κ e μ (initial d) (0,x) ∧ primaryZero (initial d) (0,x) ∧
    continuumGauss e (initial d) (0,x) = 0

theorem initial_constraints (hk : κ ≠ 0) (he : e ≠ 0)
    (hd : ContDiff ℝ ∞ d) (hp : FieldPeriodic (fun z => d z.2)) (ha : ∀ x, (d x).1.1 ∈ admissibleConfigs) (h : Constrained κ e μ d) :
    ∃ (T : ℝ) (f : Fields), 0 < T ∧ (∀ x, fieldValue f (0,x) = d x) ∧
      Spacetime κ e μ T (initial d) f := by
  obtain ⟨T,f,S⟩ := spacetime hk he (initial_regular hd ha) (initial_periodic hp) ha h
  exact ⟨T,f,S.pos,S.eq,S⟩

theorem initial_continuum (hk : κ ≠ 0) (he : e ≠ 0)
    (hd : ContDiff ℝ ∞ d) (hp : FieldPeriodic (fun z => d z.2))
    {U : Set V} (ho : IsOpen U) (hc : Convex ℝ U) (had : U ⊆ admissibleConfigs)
    (cover : ∀ x ∈ cube, (d x).1.1 ∈ U) (h : Constrained κ e μ d) :
    ∃ (T : ℝ) (f : Fields), 0 < T ∧ (∀ x, fieldValue f (0,x) = d x) ∧
      Spacetime κ e μ T (initial d) f ∧ SmoothGrid κ e μ (initial d) f T := by
  have p := initial_periodic hp
  have a := chart_admissible p had cover
  obtain ⟨T,f,S,L⟩ := continuum hk he (initial_regular hd a) p ho hc had cover h
  exact ⟨T,f,S.pos,S.eq,S,L⟩

#print axioms initial_constraints
#print axioms initial_continuum
end EMKG.Full.Geometry.Charged.Jets.Cauchy
