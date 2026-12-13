import VariationalLaw

/-! Spatially constant fields and their unrestricted Hamiltonian equations.
Variations of the spatial derivatives give constant fluxes at fixed time.
Their divergences vanish while all six canonical variations remain free. -/
noncomputable section
namespace EMKG.Full.Geometry
open Set Physical Repair.Midpoint Repair.Midpoint.Gauge
open scoped ContDiff RealInnerProductSpace
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 160000

def homogeneous (v : ℝ → CanonicalPoint) : Fields where
  X z := (v z.1).1.1
  P z := (v z.1).1.2
  A i z := (v z.1).2.1.1 i
  φ z := (v z.1).2.1.2
  E i z := (v z.1).2.2.1 i
  p z := (v z.1).2.2.2

def zeroJet (w : CanonicalPoint) : OJet :=
  ((w.1.1,w.1.2,0,0), (w.2.1.2,w.2.2.2), (w.2.1.1,w.2.2.1), (0,0), 0)

def homogeneousH (κ e μ : ℝ) (w : CanonicalPoint) : ℝ :=
  continuumDensity κ e μ (zeroJet w)

theorem homogeneous_value (v : ℝ → CanonicalPoint) (z : SpaceTime) :
    fieldValue (homogeneous v) z = v z.1 := rfl

theorem homogeneous_periodic (v : ℝ → CanonicalPoint) : PeriodicFields (homogeneous v) :=
  ⟨fun _ _ _ _ => rfl,fun _ _ _ _ => rfl,fun _ _ _ _ _ => rfl,fun _ _ _ _ => rfl,
    fun _ _ _ _ _ => rfl,fun _ _ _ _ => rfl⟩

theorem homogeneous_regular (v : ℝ → CanonicalPoint) (hv : ContDiff ℝ ∞ v)
    (hd : ∀ t, 0 < (q (v t).1.1).det) (hN : ∀ t, 0 < N (v t).1.1) :
    RegularFields (homogeneous v) := by
  have H := hv.comp (contDiff_fst (F := Spatial))
  exact ⟨H.fst.fst,H.fst.snd,contDiff_pi.mp H.snd.fst.fst,H.snd.fst.snd,
    contDiff_pi.mp H.snd.snd.fst,H.snd.snd.snd,fun z => hd z.1,fun z => hN z.1⟩

theorem spatial_invariant {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {g : SpaceTime → B} (hg : ContDiff ℝ ∞ g) (h : ∀ t x, g (t,x) = g (t,0))
    (z : SpaceTime) (i : Axis) : spatialD g z i = 0 := by
  have H : HasDerivAt (fun r : ℝ => z + r • direction i) (direction i) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (direction i)).const_add z
  have d := (hg.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt_of_eq 0 H (by simp)
  have he (r : ℝ) : g (z + r • direction i) = g (z.1,0) := by
    calc
      _ = g ((z + r • direction i).1,0) := h _ _
      _ = _ := by simp [direction]
  change HasDerivAt (fun r : ℝ => g (z + r • direction i)) _ 0 at d
  simp only [he] at d
  exact d.unique (hasDerivAt_const _ _)

theorem homogeneous_jet (v : ℝ → CanonicalPoint) (hv : ContDiff ℝ ∞ v) (z : SpaceTime) :
    fieldJet (homogeneous v) z = zeroJet (v z.1) := by
  have H := hv.comp (contDiff_fst (F := Spatial))
  have X := spatial_invariant (g := (homogeneous v).X) H.fst.fst (fun _ _ => rfl) z
  have φ := spatial_invariant (g := (homogeneous v).φ) H.snd.fst.snd (fun _ _ => rfl) z
  have A (i : Axis) := spatial_invariant (g := (homogeneous v).A i)
    (contDiff_pi.mp H.snd.fst.fst i) (fun _ _ => rfl) z
  simp only [fieldJet, funext X, funext φ, A, sub_self]
  rfl

theorem homogeneous_time (v : ℝ → CanonicalPoint) (hv : ContDiff ℝ ∞ v) (z : SpaceTime) :
    timeField (homogeneous v) z = deriv v z.1 := by
  have at_time {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] (g : SpaceTime → B)
      (hg : ContDiff ℝ ∞ g) : HasDerivAt (fun s => g (s,z.2)) (fderiv ℝ g z timeAxis) z.1 := by
    exact (hg.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt_of_eq _
      ((hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2)) rfl
  have H := hv.comp (contDiff_fst (F := Spatial))
  let f := homogeneous v
  have d : HasDerivAt v (timeField f z) z.1 :=
    ((at_time f.X H.fst.fst).prodMk (at_time f.P H.fst.snd)).prodMk
      (((hasDerivAt_pi.mpr fun i => at_time (f.A i) (contDiff_pi.mp H.snd.fst.fst i)).prodMk
        (at_time f.φ H.snd.fst.snd)).prodMk
        ((hasDerivAt_pi.mpr fun i => at_time (f.E i) (contDiff_pi.mp H.snd.snd.fst i)).prodMk
          (at_time f.p H.snd.snd.snd)))
  exact d.deriv.symm

private theorem finite_pair_ext (a b : CanonicalPoint) (h : ∀ w, pointOmega a w = pointOmega b w) :
    a = b := by
  let r := fun _ : SpaceTime => a-b
  let z : SpaceTime := (0,0)
  apply sub_eq_zero.mp
  apply dualTest_zero r z
  exact (pointOmega_sub_left a b _).trans (sub_eq_zero.mpr (h _))

private theorem affine_tangent {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] (u w : B) :
    HasDerivAt (fun r : ℝ => u + r • w) w 0 := by
  simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add u

theorem homogeneous_line_change {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (F : B → ℝ) (a b : B) (hf : DifferentiableAt ℝ F a) :
    HasDerivAt (fun r : ℝ => F (a + r • b)) (fderiv ℝ F a b) 0 :=
  hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 (affine_tangent a b) (by simp)

theorem zeroJet_affine (a w : CanonicalPoint) (r : ℝ) :
    zeroJet (a + r • w) = zeroJet a + r • zeroJet w := by
  simp only [zeroJet, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero]

theorem homogeneous_law (κ e μ τ : ℝ) (v : ℝ → CanonicalPoint) (hv : ContDiff ℝ ∞ v)
    (hd : ∀ t, 0 < (q (v t).1.1).det) (hN : ∀ t, 0 < N (v t).1.1)
    (hcan : ∀ t ∈ Icc 0 τ, ∀ w : CanonicalPoint,
      HasDerivAt (fun r : ℝ => homogeneousH κ e μ (v t + r • w)) (pointOmega (deriv v t) w) 0) :
    VariationalLaw κ e μ τ (homogeneous v) := by
  let f := homogeneous v
  have hf := homogeneous_regular v hv hd hN
  apply (variational_iff κ e μ f hf (homogeneous_periodic v) τ).mpr
  intro t ht x
  let z : SpaceTime := (t,x)
  let g := continuumFlux κ e μ f
  have hg := continuumFlux_smooth κ e μ f hf
  have same (s : ℝ) (y : Spatial) : g (s,y) = g (s,0) := by
    simp only [g, continuumFlux, f, homogeneous_jet v hv]
  rw [homogeneous_time v hv]
  apply finite_pair_ext
  intro w
  have hs := (continuumDensity_smooth κ e μ f hf z).differentiableAt (by simp)
  have dd := homogeneous_line_change _ _ (zeroJet w) hs
  have workAt := represent_pair (fderiv ℝ (continuumDensity κ e μ) (fieldJet f z)) (zeroJet w)
  rw [show fieldJet f z = zeroJet (v t) from homogeneous_jet v hv z] at dd
  have D := hcan t ht w
  simp only [homogeneousH, zeroJet_affine] at D
  have value : pointOmega (deriv v t) w = odot (g z) (zeroJet w) :=
    by
      change _ = odot (represent _) _
      rw [workAt,homogeneous_jet v hv z]
      exact D.unique dd
  let u := homogeneous (fun _ => w)
  have hX : ContDiff ℝ ∞ u.X := contDiff_const
  have hφ : ContDiff ℝ ∞ u.φ := contDiff_const
  have hA (i : Axis) : ContDiff ℝ ∞ (u.A i) := contDiff_const
  have C (i : Axis) : spatialD (current g u i) z i = 0 := by
    apply spatial_invariant (current_smooth hg u hX hφ hA i)
    intro s y
    simp only [current, u, homogeneous]
    rw [show continuumFlux κ e μ f (s,y) = continuumFlux κ e μ f (s,0) from same s y]
  have work := euler_work (g := g) hg u hX hφ hA z
  rw [homogeneous_jet _ contDiff_const, homogeneous_value] at work
  simp only [C, Finset.sum_const_zero,add_zero] at work
  exact value.trans work

#print axioms homogeneous_jet
#print axioms homogeneous_law
end EMKG.Full.Geometry
