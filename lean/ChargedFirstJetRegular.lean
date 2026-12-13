import ChargedFirstJet
import EvolvingChart

/-! Regular realization of the Hamiltonian first jet. A smooth time
cutoff preserves the germ at zero, and every time slice is admissible.
Only the derivative at zero is prescribed by the Hamiltonian. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.SpatialData
open Set Filter Physical Metric Repair.Midpoint
open scoped Real ContDiff Topology
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem torus_representative (x : Spatial) :
    ∃ y ∈ cube, ∀ j, ∃ k : ℤ, x j = y j + (k : ℝ) * (2 * π) := by
  have hper : 0 < 2 * π := by positivity
  let y (j : Axis) := Int.fract (x j / (2 * π)) * (2 * π)
  refine ⟨y, ⟨?_, ?_⟩, ?_⟩
  · intro j
    exact mul_nonneg (Int.fract_nonneg _) hper.le
  · intro j
    exact mul_le_of_le_one_left hper.le (Int.fract_lt_one _).le
  · intro j
    refine ⟨⌊x j / (2 * π)⌋, ?_⟩
    unfold y Int.fract
    rw [sub_mul, div_mul_cancel₀ _ hper.ne', sub_add_cancel]

private theorem admissible_tube {X : SpaceTime → V} (hx : Continuous X)
    (hp : FieldPeriodic X) (h0 : ∀ x : Spatial, X (0,x) ∈ admissibleConfigs) :
    ∃ δ > 0, ∀ z : SpaceTime, z.1 ∈ ball (0:ℝ) δ → X z ∈ admissibleConfigs := by
  have incl : ({0} : Set ℝ) ×ˢ cube ⊆ X ⁻¹' admissibleConfigs := by
    rintro ⟨t,x⟩ ⟨(rfl : t=0),_⟩
    exact h0 x
  obtain ⟨A,B,hA,_,ha,hb,hsub⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc
    (admissible_open.preimage hx) incl
  obtain ⟨δ,hδ,ballA⟩ := Metric.mem_nhds_iff.mp
    (hA.mem_nhds (singleton_subset_iff.mp ha))
  refine ⟨δ,hδ,?_⟩
  rintro ⟨t,x⟩ ht
  obtain ⟨y,hy,hxy⟩ := torus_representative x
  rw [hp t x y hxy]
  exact hsub ⟨ballA ht,hb hy⟩

variable (d : SpatialData) (κ e μ : ℝ)

theorem firstJet_retime_gauss (r : ℝ → ℝ) (he : e≠0) (z : SpaceTime) :
    continuumGauss e (retime (d.firstJet κ e μ) r) z = 0 := by
  have H : charge ((retime (d.firstJet κ e μ) r).p z) ((retime (d.firstJet κ e μ) r).φ z) =
      charge ((d.fields κ e μ).p z) ((d.fields κ e μ).φ z) := by
    simp [retime,firstJet,charge,fields]
    ring
  rw [continuumGauss,H]
  exact d.gauss κ e μ he z

theorem firstJet_admissible :
    ∃ f : Fields, RegularFields f ∧ PeriodicFields f ∧ AgreeAt 0 f (d.firstJet κ e μ) ∧
      (e≠0 → ∀ z, continuumGauss e f z = 0) ∧ ∀ z, f.X z ∈ admissibleConfigs := by
  let b := d.firstJet κ e μ
  have H := d.firstJet_smooth κ e μ
  have p := d.firstJet_periodic κ e μ
  have start (x : Spatial) : b.X (0,x) ∈ admissibleConfigs := by
    have X : b.X (0,x) = Gowdy.config 1 1 := congrArg (fun y => y.1.1) (d.firstJet_initial κ e μ x)
    rw [X]
    have pos : 0 < N (Gowdy.config 1 1) := (d.regular κ e μ).lapse (0,x)
    exact ⟨Gowdy.metric_positive _ _ zero_lt_one zero_lt_one,pos,
      by simp [Timelike,Gowdy.shift_config]⟩
  obtain ⟨δ,hδ,good⟩ := admissible_tube (X:=b.X) H.fst.fst.continuous p.X start
  let I := ball (0:ℝ) δ
  have reg : SlabRegular I b := ⟨fun _ _ => H.fst.fst.contDiffAt,fun _ _ => H.fst.snd.contDiffAt,
    fun i _ _ => (contDiff_pi.mp H.snd.fst.fst i).contDiffAt,fun _ _ => H.snd.fst.snd.contDiffAt,
    fun i _ _ => (contDiff_pi.mp H.snd.snd.fst i).contDiffAt,fun _ _ => H.snd.snd.snd.contDiffAt,
    fun z hz => (good z hz).1.det_pos,fun z hz => (good z hz).2.1⟩
  have per : SlabPeriodic I b := ⟨fun t _ => p.X t,fun t _ => p.P t,fun i t _ => p.A i t,
    fun t _ => p.φ t,fun i t _ => p.E i t,fun t _ => p.p t⟩
  have sub : Icc (0:ℝ) 0 ⊆ I := by
    rw [Icc_self,singleton_subset_iff]
    exact mem_ball_self hδ
  obtain ⟨r,hr,ht,heq⟩ := time_cutoff I 0 le_rfl isOpen_ball (convex_ball _ _) sub
  refine ⟨retime b r,retime_regular reg hr ht,retime_periodic per ht,?_,
    d.firstJet_retime_gauss κ e μ r,fun z => good (r z.1,z.2) (ht z.1)⟩
  filter_upwards [heq 0 ⟨le_rfl,le_rfl⟩] with s h x
  simp only [b,fieldValue,retime,h]

theorem firstJet_regularized :
    ∃ f : Fields, RegularFields f ∧ PeriodicFields f ∧ AgreeAt 0 f (d.firstJet κ e μ) ∧
      (e≠0 → ∀ z, continuumGauss e f z = 0) := by
  obtain ⟨f,hf,hp,hg,hz,_⟩ := d.firstJet_admissible κ e μ
  exact ⟨f,hf,hp,hg,hz⟩

#print axioms firstJet_admissible
#print axioms firstJet_regularized
end EMKG.Full.Geometry.Charged.SpatialData
