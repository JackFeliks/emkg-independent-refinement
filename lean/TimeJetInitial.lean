import TimeJetExamples

/-! Real analyticity of the constant-time extensions of the explicit
constraint data. This only concerns the initial profiles and the algebraic
Legendre transform, independently of any evolution. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Physical Real
open scoped Matrix ContDiff Real
set_option maxHeartbeats 2100000
set_option maxRecDepth 8192

private theorem analytic_momentum (κ : ℝ) (X : V) {k : SpaceTime → Mat}
    (hk : ∀ i j, ContDiff ℝ ω (fun z => k z i j)) :
    ContDiff ℝ ω (fun z => initialMomentum κ X (k z)) := by
  change ContDiff ℝ ω (packInitial ∘ (fun z => (admPi κ X (k z),(0 : ℝ),(0 : Spatial))))
  refine packInitial.contDiff.comp (ContDiff.prodMk ?_ contDiff_const)
  have hi (i j : Axis) : ContDiff ℝ ω (fun _ : SpaceTime => (q X)⁻¹ i j) := contDiff_const
  have mm {A B : SpaceTime → Mat} (hA : ∀ i j, ContDiff ℝ ω (fun z => A z i j))
      (hB : ∀ i j, ContDiff ℝ ω (fun z => B z i j)) (i j : Axis) :
      ContDiff ℝ ω (fun z => (A z * B z) i j) :=
    by simpa only [Matrix.mul_apply] using (ContDiff.sum (s := Finset.univ) fun m _ => (hA i m).mul (hB m j))
  have tr : ContDiff ℝ ω (fun z => (shape X (k z)).trace) :=
    by simpa only [shape,Matrix.trace,Matrix.diag_apply] using
        (ContDiff.sum (s := Finset.univ) fun m _ => mm hk hi m m)
  exact contDiff_pi.mpr fun i => contDiff_pi.mpr fun j =>
    contDiff_const.mul ((mm (mm hi hk) hi i j).sub (tr.mul (hi i j)))

private theorem profile_energy (d : SpatialData) (e μ : ℝ)
    (B : ContDiff ℝ ω d.B) (P : ContDiff ℝ ω d.P) : ContDiff ℝ ω (d.energy e μ) := by
  have D : ContDiff ℝ ω (deriv d.B) :=
    (B.fderiv_right (m:=ω) (by simp)).clm_apply contDiff_const
  exact (((((B.pow 2).add (P.pow 2)).add ((D.neg.div_const e).pow 2)).add contDiff_const).div_const 2)

private theorem canonical_profile (d : SpatialData) (κ e μ : ℝ)
    (B : ContDiff ℝ ω d.B) (P : ContDiff ℝ ω d.P)
    {k : SpaceTime → Mat} (hk : ∀ i j, ContDiff ℝ ω (fun z => k z i j))
    {A : Axis → SpaceTime → ℝ} (hA : ∀ i, ContDiff ℝ ω (A i)) :
    ContDiff ℝ ω (fieldValue {d.fields κ e μ with
      P := fun z => initialMomentum κ (Gowdy.config 1 1) (k z), A := A}) := by
  have x : ContDiff ℝ ω (fun z : SpaceTime => z.2 0) := by fun_prop
  have D : ContDiff ℝ ω (deriv d.B) :=
    (B.fderiv_right (m:=ω) (by simp)).clm_apply contDiff_const
  have E (i : Axis) : ContDiff ℝ ω ((d.fields κ e μ).E i) := by
    simp only [SpatialData.fields]
    split_ifs
    · exact B.comp x
    · exact contDiff_const
  exact (contDiff_const.prodMk (analytic_momentum κ _ hk)).prodMk
    (((contDiff_pi.mpr hA).prodMk contDiff_const).prodMk
      ((contDiff_pi.mpr E).prodMk ((P.comp x).prodMk ((D.comp x).neg.div_const e))))

theorem spatial_profiles_analytic (d : SpatialData) (κ e μ : ℝ)
    (B : ContDiff ℝ ω d.B) (P : ContDiff ℝ ω d.P) :
    AnalyticOnNhd ℝ (fieldValue (d.fields κ e μ)) Set.univ := by
  have x : ContDiff ℝ ω (fun z : SpaceTime => z.2 0) := by fun_prop
  have V : ContDiff ℝ ω (d.longitudinal κ e μ) :=
    contDiff_const.sub (contDiff_const.mul (profile_energy d e μ B P))
  have K (i j : Axis) : ContDiff ℝ ω (fun z => d.secondForm κ e μ z i j) := by
    fin_cases i <;> fin_cases j
    · exact V.comp x
    all_goals exact contDiff_const
  have H := canonical_profile d κ e μ B P K (A := fun _ _ => 0) (fun _ => contDiff_const)
  exact fun _ _ => H.contDiffAt.analyticAt

theorem magnetic_profiles_analytic (d : MagneticData) (κ e μ : ℝ)
    (B : ContDiff ℝ ω d.B) (P : ContDiff ℝ ω d.P) (L : ContDiff ℝ ω d.L) :
    AnalyticOnNhd ℝ (fieldValue (d.fields κ e μ)) Set.univ := by
  have x : ContDiff ℝ ω (fun z : SpaceTime => z.2 0) := by fun_prop
  have D : ContDiff ℝ ω (deriv d.L) :=
    (L.fderiv_right (m:=ω) (by simp)).clm_apply contDiff_const
  have J : ContDiff ℝ ω (d.offDiag κ) := contDiff_const.mul (B.mul L)
  have S : ContDiff ℝ ω (d.energy e μ) :=
    (profile_energy d.toSpatialData e μ B P).add
      (((D.pow 2).add (((contDiff_const (c := e)).mul L).pow 2)).div_const 2)
  have V : ContDiff ℝ ω (d.longitudinal κ e μ) :=
    (contDiff_const.sub (contDiff_const.mul S)).sub (J.pow 2)
  have K (i j : Axis) : ContDiff ℝ ω (fun z => d.secondForm κ e μ z i j) := by
    fin_cases i <;> fin_cases j
    · exact V.comp x
    · exact J.comp x
    · exact contDiff_const
    · exact J.comp x
    all_goals exact contDiff_const
  have A (i : Axis) : ContDiff ℝ ω ((d.fields κ e μ).A i) := by
    simp only [MagneticData.fields]
    split_ifs
    · exact L.comp x
    · exact contDiff_const
  have H := canonical_profile d.toSpatialData κ e μ B P K A
  exact fun _ _ => H.contDiffAt.analyticAt

theorem sine_analytic : AnalyticOnNhd ℝ (fieldValue (sineData.fields 1 2 1)) Set.univ :=
  spatial_profiles_analytic sineData 1 2 1 contDiff_sin contDiff_const

theorem magnetic_analytic : AnalyticOnNhd ℝ (fieldValue (magneticExample.fields 1 2 1)) Set.univ :=
  magnetic_profiles_analytic magneticExample 1 2 1 (contDiff_const.add contDiff_sin)
    contDiff_const (contDiff_const.add contDiff_sin)

#print axioms sine_analytic
#print axioms magnetic_analytic
end EMKG.Full.Geometry.Charged.Jets
