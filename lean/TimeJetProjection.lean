import TimeJetRegular
import TimeJetContact
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Exact Gauss projection preserving the prescribed initial time jet.
A smooth cutoff leaves first scalar components of at least 1/2 unchanged. Near the initial torus only the second momentum changes.
The entire geometry and electromagnetic fields are fixed at all times. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Filter Repair.Midpoint
open scoped ContDiff Topology
set_option maxHeartbeats 1800000

variable {g : Fields} {e : ℝ} {n : ℕ}

private def positivePart (x : ℝ) := 1 + Real.smoothTransition (4*x-1) * (x-1)

private theorem positivePart_eq {x : ℝ} (h : 1/2 ≤ x) : positivePart x = x := by
  unfold positivePart
  rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 4*x-1)]
  ring

private theorem positivePart_pos (x : ℝ) : 0 < positivePart x := by
  rcases le_or_gt (1/2) x with h|h
  · rw [positivePart_eq h]
    linarith
  unfold positivePart
  rcases le_or_gt (4*x-1) 0 with l|l
  · rw [Real.smoothTransition.zero_of_nonpos l]
    simp
  have H := mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one (4*x-1))
    (show 0 ≤ 1-x by linarith)
  linarith

private theorem positivePart_smooth : ContDiff ℝ ∞ positivePart := by
  unfold positivePart
  fun_prop

theorem continuumGauss_smooth (e : ℝ) (hg : RegularFields g) :
    ContDiff ℝ ∞ (continuumGauss e g) := by
  have S (i : Axis) : ContDiff ℝ ∞ (fun z => spatialD (g.E i) z i) :=
    field_derivative_smooth (hg.E i) (direction i)
  unfold continuumGauss
  simp only [Fin.sum_univ_three,charge]
  exact (((S 0).add (S 1)).add (S 2)).add (contDiff_const.mul
    ((hg.p.snd.mul hg.φ.fst).sub (hg.p.fst.mul hg.φ.snd)))

theorem continuumGauss_periodic (e : ℝ) (hg : RegularFields g) (hp : PeriodicFields g) :
    FieldPeriodic (continuumGauss e g) := by
  intro t x y h
  have K (i : Axis) : spatialD (g.E i) (t,x) i = spatialD (g.E i) (t,y) i :=
    field_derivative_periodic (hg.E i) (hp.E i) (direction i) t x y h
  simp only [continuumGauss,K,hp.p t x y h,hp.φ t x y h]

private def pointProjection (e : ℝ) (u : CanonicalPoint × ℝ) : CanonicalPoint :=
  (u.1.1, (u.1.2.1.1,positivePart u.1.2.1.2.1,u.1.2.1.2.2),
    u.1.2.2.1,u.1.2.2.2.1,
    (u.1.2.2.2.2 * u.1.2.1.2.1 - u.2/e) / positivePart u.1.2.1.2.1)

private theorem pointProjection_smooth (e : ℝ) : ContDiff ℝ ∞ (pointProjection e) := by
  have X : ContDiff ℝ ∞ (fun u : CanonicalPoint × ℝ => u.1.2.1.2.1) :=
    contDiff_fst.snd.fst.snd.fst
  have Y := positivePart_smooth.comp X
  have P : ContDiff ℝ ∞ (fun u : CanonicalPoint × ℝ => u.1.2.2.2.2) :=
    contDiff_fst.snd.snd.snd.snd
  exact contDiff_fst.fst.prodMk
    ((contDiff_fst.snd.fst.fst.prodMk (Y.prodMk contDiff_fst.snd.fst.snd.snd)).prodMk
      (contDiff_fst.snd.snd.fst.prodMk (contDiff_fst.snd.snd.snd.fst.prodMk
        (((P.mul X).sub (contDiff_snd.div_const e)).div Y (fun _ => (positivePart_pos _).ne')))))

def projectGauss (e : ℝ) (g : Fields) : Fields :=
  unpack (fun z => pointProjection e (fieldValue g z,continuumGauss e g z))

theorem projectGauss_regular (e : ℝ) (hg : RegularFields g) :
    RegularFields (projectGauss e g) := by
  have H := (pointProjection_smooth e).comp ((field_smooth hg).prodMk (continuumGauss_smooth e hg))
  exact ⟨hg.X,hg.P,hg.A,H.snd.fst.snd,hg.E,H.snd.snd.snd,hg.det,hg.lapse⟩

theorem projectGauss_periodic (e : ℝ) (hg : RegularFields g) (hp : PeriodicFields g) :
    PeriodicFields (projectGauss e g) := by
  apply unpack_periodic
  intro t x y h
  simp only [field_periodic hp t x y h,continuumGauss_periodic e hg hp t x y h]

theorem projectGauss_exact (he : e≠0) (g : Fields) (z : SpaceTime) :
    continuumGauss e (projectGauss e g) z = 0 := by
  change (∑ i, spatialD (g.E i) z i) + e * ((((g.p z).2 * (g.φ z).1 -
    continuumGauss e g z/e) / positivePart (g.φ z).1)*positivePart (g.φ z).1 -
    (g.p z).1 * (g.φ z).2) = 0
  rw [div_mul_cancel₀ _ (positivePart_pos _).ne',continuumGauss,charge]
  field_simp
  ring

theorem projectGauss_fixed (e : ℝ) (g : Fields) :
    (projectGauss e g).X = g.X ∧ (projectGauss e g).P = g.P ∧
    (projectGauss e g).A = g.A ∧ (projectGauss e g).E = g.E ∧
    (∀ z, ((projectGauss e g).φ z).2 = (g.φ z).2) ∧
    (∀ z, ((projectGauss e g).p z).1 = (g.p z).1) :=
  ⟨rfl,rfl,rfl,rfl,fun _ => rfl,fun _ => rfl⟩

theorem projectGauss_formula (e : ℝ) (g : Fields) {z : SpaceTime} (h : 1/2 ≤ (g.φ z).1) :
    (projectGauss e g).φ z = g.φ z ∧
    (projectGauss e g).p z = ((g.p z).1, (g.p z).2 - continuumGauss e g z/(e*(g.φ z).1)) := by
  have hn : (g.φ z).1 ≠ 0 := by linarith
  simp only [projectGauss,unpack,pointProjection,fieldValue,positivePart_eq h,sub_div,
    mul_div_cancel_right₀ _ hn,div_div]
  exact ⟨trivial,trivial⟩

private theorem pointProjection_zero (e : ℝ) (u : CanonicalPoint) (h : 1/2 ≤ u.2.1.2.1) :
    pointProjection e (u,0) = u := by
  have hn : u.2.1.2.1 ≠ 0 := by linarith
  simp only [pointProjection,positivePart_eq h,zero_div,sub_zero,mul_div_cancel_right₀ _ hn]

theorem projectGauss_contact (hg : RegularFields g)
    (hφ : ∀ x : Spatial, 1/2 < (g.φ (0,x)).1)
    (hz : Contact n (continuumGauss e g) 0) :
    Contact n (fieldValue (projectGauss e g)) (fieldValue g) := by
  have H : Contact n (fieldValue g) (fieldValue g) := fun _ _ _ => rfl
  have hs := field_smooth hg
  have hz0 : ContDiff ℝ ∞ (0 : SpaceTime → ℝ) := contDiff_const
  have S := continuumGauss_smooth e hg
  have C := (H.pair hz hs hs S hz0).comp (hs.prodMk S) (hs.prodMk hz0)
    (F:=pointProjection e) (fun _ => (pointProjection_smooth e).contDiffAt)
    (fun _ => (pointProjection_smooth e).contDiffAt)
  intro k hk x
  have K : (fun z => pointProjection e (fieldValue g z,0)) =ᶠ[𝓝 (0,x)] fieldValue g := by
    filter_upwards [hg.φ.fst.continuous.continuousAt.eventually (lt_mem_nhds (hφ x))]
      with z h
    exact pointProjection_zero e _ h.le
  exact (C k hk x).trans (D_of_germ K k).self_of_nhds

theorem gauss_projection (he : e≠0) (hg : RegularFields g) (hp : PeriodicFields g)
    (ha : ∀ z, g.X z ∈ admissibleConfigs) (hφ : ∀ x : Spatial, g.φ (0,x) = (1,0))
    (hz : Contact (n+1) (continuumGauss e g) 0) :
    ∃ f : Fields, RegularFields f ∧ PeriodicFields f ∧ (∀ z, f.X z ∈ admissibleConfigs) ∧
      (∀ z, continuumGauss e f z = 0) ∧ Contact (n+1) (fieldValue f) (fieldValue g) := by
  refine ⟨projectGauss e g,projectGauss_regular e hg,projectGauss_periodic e hg hp,
    ha,projectGauss_exact he g,projectGauss_contact hg ?_ hz⟩
  intro x
  rw [hφ]
  norm_num

/-- A single correction works simultaneously for every order of
vanishing. The input need only have first scalar component above 1/2
at the initial torus. No global nonvanishing hypothesis is needed. -/
theorem gauss_projection_uniform (he : e≠0) (hg : RegularFields g) (hp : PeriodicFields g)
    (ha : ∀ z, g.X z ∈ admissibleConfigs) (hφ : ∀ x : Spatial, 1/2 < (g.φ (0,x)).1) :
    ∃ f : Fields, RegularFields f ∧ PeriodicFields f ∧ (∀ z, f.X z ∈ admissibleConfigs) ∧
      (∀ z, continuumGauss e f z = 0) ∧
      (∀ n, Contact n (continuumGauss e g) 0 → Contact n (fieldValue f) (fieldValue g)) ∧
      f.X = g.X ∧ f.P = g.P ∧ f.A = g.A ∧ f.E = g.E ∧
      ∀ z, 1/2 ≤ (g.φ z).1 → f.φ z = g.φ z ∧
        f.p z = ((g.p z).1,(g.p z).2 - continuumGauss e g z/(e*(g.φ z).1)) := by
  exact ⟨projectGauss e g,projectGauss_regular e hg,projectGauss_periodic e hg hp,ha,
    projectGauss_exact he g,fun _ => projectGauss_contact hg hφ,rfl,rfl,rfl,rfl,
    fun _ => projectGauss_formula e g⟩

#print axioms gauss_projection_uniform
#print axioms projectGauss_formula
#print axioms gauss_projection
end EMKG.Full.Geometry.Charged.Jets
