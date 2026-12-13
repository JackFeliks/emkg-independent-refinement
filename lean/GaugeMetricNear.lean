import RatePiVariation

/-! Compact localization of a metric perturbation. Uniformly small
parameters keep the determinant and lapse positive on the whole
spacetime while retaining the prescribed germ at the testing time. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open Set Filter Metric
open scoped Real Topology Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {f : Fields} {W : SpaceTime → V}

private theorem in_cell (x : Spatial) :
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

def metricVariation (f : Fields) (W : SpaceTime → V) (r : ℝ) : Fields :=
  { f with X := f.X + r • W }

theorem metricVariation_periodic (hp : PeriodicFields f) (pW : FieldPeriodic W) (r : ℝ) :
    PeriodicFields (metricVariation f W r) := by
  refine ⟨?_,hp.P,hp.A,hp.φ,hp.E,hp.p⟩
  intro t x y h
  simp only [metricVariation,Pi.add_apply,Pi.smul_apply,hp.X t x y h,pW t x y h]

theorem metric_near (hf : RegularFields f) (hp : PeriodicFields f)
    (hW : ContDiff ℝ ∞ W) (pW : FieldPeriodic W) (t : ℝ) :
    ∃ U : SpaceTime → V, ContDiff ℝ ∞ U ∧ FieldPeriodic U ∧
      (∀ x : Spatial, U =ᶠ[𝓝 (t,x)] W) ∧
      ∀ᶠ r : ℝ in 𝓝 0, RegularFields (metricVariation f U r) := by
  let χ : ContDiffBump t := ⟨1,2,by norm_num,by norm_num⟩
  let U (z : SpaceTime) := χ z.1 • W z
  have hU : ContDiff ℝ ∞ U := (χ.contDiff.comp contDiff_fst).smul hW
  have pU : FieldPeriodic U := by
    intro b x y h
    simp only [U,pW b x y h]
  refine ⟨U,hU,pU,?_,?_⟩
  · intro x
    have H : Tendsto (Prod.fst : SpaceTime → ℝ) (𝓝 (t,x)) (𝓝 t) :=
      continuous_fst.continuousAt
    filter_upwards [H.eventually (closedBall_mem_nhds t χ.rIn_pos)] with z hz
    simp only [U,χ.one_of_mem_closedBall hz,one_smul]
  let K := tsupport χ ×ˢ cube
  have hK : IsCompact K := χ.hasCompactSupport.prod isCompact_Icc
  let X (p : ℝ × SpaceTime) := f.X p.2 + p.1 • U p.2
  have Xc : ContDiff ℝ ∞ X := (hf.X.comp contDiff_snd).add
    (contDiff_fst.smul (hU.comp contDiff_snd))
  have D : Continuous (fun p => (q (X p)).det) :=
    continuous_iff_continuousAt.mpr fun _ =>
      (cd_det (M:=fun p => q (X p)) (fun i j => cd_q Xc.contDiffAt i j)).continuousAt
  have L : Continuous (fun p => N (X p)) :=
    continuous_iff_continuousAt.mpr fun _ => (cd_N Xc.contDiffAt).continuousAt
  let A := {p : ℝ × SpaceTime | 0 < (q (X p)).det ∧ 0 < N (X p)}
  have O : IsOpen A := (isOpen_lt continuous_const D).inter (isOpen_lt continuous_const L)
  have incl : ({0} : Set ℝ) ×ˢ K ⊆ A := by
    rintro ⟨r,z⟩ ⟨(rfl : r = 0),_⟩
    simpa [A,X] using And.intro (hf.det z) (hf.lapse z)
  obtain ⟨J,B,ho,_,hJ,hB,hA⟩ := generalized_tube_lemma isCompact_singleton hK O incl
  filter_upwards [ho.mem_nhds (singleton_subset_iff.mp hJ)] with r hr
  have good (z : SpaceTime) : (r,z) ∈ A := by
    by_cases hz : z.1 ∈ tsupport χ
    · obtain ⟨y,hy,H⟩ := in_cell z.2
      have ok : (r,z.1,y) ∈ A := hA (mk_mem_prod hr (hB (mk_mem_prod hz hy)))
      have E : X (r,z) = X (r,z.1,y) := (metricVariation_periodic hp pU r).X z.1 z.2 y H
      change 0 < (q (X (r,z))).det ∧ 0 < N (X (r,z))
      rw [E]
      exact ok
    · have h0 := image_eq_zero_of_notMem_tsupport hz
      simpa [A,X,U,h0] using And.intro (hf.det z) (hf.lapse z)
  exact ⟨hf.X.add (contDiff_const.smul hU),hf.P,hf.A,hf.φ,hf.E,hf.p,
    fun z => (good z).1,fun z => (good z).2⟩

#print axioms metric_near
end EMKG.Full.Geometry.Charged.Jets.ADM
