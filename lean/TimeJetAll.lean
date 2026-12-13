import TimeJetBorel
import TimeJetFormal
import TimeJetProjection
import TimeJetGaussContact
import TimeJetGaussRate
import ChargedInitLimit

/-! All orders simultaneously, with Gauss imposed at every spacetime point. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Set Filter Physical
open scoped ContDiff Topology
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000

set_option synthInstance.maxSize 8192

theorem periodic_D {v : SpaceTime → CanonicalPoint} (hs : ContDiff ℝ ∞ v)
    (hp : FieldPeriodic v) (k : ℕ) : FieldPeriodic (D k v) := by
  induction k with
  | zero => exact hp
  | succ k ih =>
    rw [D_succ]
    exact field_derivative_periodic (smooth_D hs k) ih timeAxis

theorem all_orders (κ e μ : ℝ) (b : Fields) (hb : RegularFields b)
    (hp : PeriodicFields b) (ha : ∀ x : Spatial, b.X (0,x) ∈ admissibleConfigs) :
    ∃ f : Fields, ∀ n : ℕ, Approx κ e μ b n f := by
  choose u h using formal_existence κ e μ b hb hp ha
  let a := fun k (x : Spatial) => D k (fieldValue (u k)) (0,x)
  have s (k : ℕ) : ContDiff ℝ ∞ (a k) :=
    (smooth_D (field_smooth (h k).regular) k).comp
      ((contDiff_const (c := (0:ℝ))).prodMk contDiff_id)
  have p (k : ℕ) : FieldPeriodic (fun z : SpaceTime => a k z.2) :=
    fun _ x y hxy => periodic_D (field_smooth (h k).regular)
      (field_periodic (h k).periodic) k 0 x y hxy
  obtain ⟨v,hv,pv,c⟩ := borel a s p
  have E (n : ℕ) : Contact (n+1) v (fieldValue (u n)) := by
    intro k hk x
    have le := Nat.le_of_lt_succ hk
    have eq : SliceEq (u k) (u n) := fun y => ((h k).initial y).trans ((h n).initial y).symm
    have U := formal_unique (h k).regular (h n).regular eq (h k).solves
      (fun j hj => (h n).solves j (lt_of_lt_of_le hj le))
    exact (c k x).trans (U k (Nat.lt_succ_self k) x)
  have A (x : Spatial) : (v (0,x)).1.1 ∈ admissibleConfigs := by
    rw [(E 0).start x]
    exact (h 0).good _
  obtain ⟨f,hf,pf,af,j⟩ := regularize v hv pv A
  exact ⟨f,fun n => (h n).transfer hf pf af ((j _).trans (E n))⟩

theorem all_orders_gauss (κ e μ : ℝ) (he : e≠0) (b : Fields) (hb : RegularFields b)
    (hp : PeriodicFields b) (ha : ∀ x : Spatial, b.X (0,x) ∈ admissibleConfigs)
    (hφ : ∀ x : Spatial, 1/2 < (b.φ (0,x)).1)
    (h0 : ∀ x : Spatial, continuumGauss e b (0,x) = 0) :
    ∃ f : Fields, (∀ n : ℕ, Approx κ e μ b n f) ∧ (∀ z, continuumGauss e f z = 0) := by
  obtain ⟨g,hg⟩ := all_orders κ e μ b hb hp ha
  have q := hg 0
  have s := q.regular
  have φ (x : Spatial) : 1/2 < (g.φ (0,x)).1 := by
    have H : g.φ (0,x) = b.φ (0,x) := congrArg (fun y => y.2.1.2) (q.initial x)
    rw [H]
    exact hφ x
  have slab : SlabRegular univ g :=
    ⟨fun _ _ => s.X.contDiffAt,fun _ _ => s.P.contDiffAt,fun i _ _ => (s.A i).contDiffAt,
     fun _ _ => s.φ.contDiffAt,fun i _ _ => (s.E i).contDiffAt,fun _ _ => s.p.contDiffAt,
     fun z _ => s.det z,fun z _ => s.lapse z⟩
  have G (x : Spatial) := (q.initial.gauss (mem_univ _) slab hb e x).trans (h0 x)
  have r := rate_flow_zero κ e μ he s q.periodic q.good
  obtain ⟨f,hf,pf,af,gf,c,_⟩ := gauss_projection_uniform he s q.periodic q.good φ
  exact ⟨f,fun n => (hg n).transfer hf pf af
    (c _ (gauss_contact κ e μ s (hg n).solves r G)),gf⟩

#print axioms all_orders_gauss
end EMKG.Full.Geometry.Charged.Jets
