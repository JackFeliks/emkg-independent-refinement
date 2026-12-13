import ChargedOnset

/-! A smooth periodic realization of the Hamiltonian first jet. The two
scalar shears preserve charge for every parameter value. This curve is only
claimed to have the prescribed Hamiltonian derivative at zero. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.SpatialData
open Physical Repair.Midpoint
open scoped ContDiff
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

variable (d : SpatialData) (κ e μ : ℝ)

def firstJet : Fields where
  X z := (d.fields κ e μ).X z + z.1 • (d.velocity κ e μ (0,z.2)).1.1
  P z := (d.fields κ e μ).P z + z.1 • (d.velocity κ e μ (0,z.2)).1.2
  A i z := z.1 * (d.fields κ e μ).E i z
  E := (d.fields κ e μ).E
  φ z := (d.fields κ e μ).φ z + z.1 • (d.fields κ e μ).p z
  p z := (d.fields κ e μ).p z - (z.1*μ^2) •
    ((d.fields κ e μ).φ z + z.1 • (d.fields κ e μ).p z)

theorem firstJet_initial (x : Spatial) :
    fieldValue (d.firstJet κ e μ) (0,x) = fieldValue (d.fields κ e μ) (0,x) := by
  simp [fieldValue,firstJet,fields]

theorem firstJet_smooth : ContDiff ℝ ∞ (fieldValue (d.firstJet κ e μ)) := by
  have H := d.regular κ e μ
  have L := (d.velocity_law κ e μ).1.comp
    (by fun_prop : ContDiff ℝ ∞ (fun z : SpaceTime => ((0:ℝ),z.2)))
  have F := H.φ.add (contDiff_fst.smul H.p)
  exact ((H.X.add (contDiff_fst.smul L.fst.fst)).prodMk
    (H.P.add (contDiff_fst.smul L.fst.snd))).prodMk
    (((contDiff_pi.mpr (fun i => contDiff_fst.mul (H.E i))).prodMk F).prodMk
      ((contDiff_pi.mpr H.E).prodMk (H.p.sub ((contDiff_fst.mul contDiff_const).smul F))))

theorem firstJet_periodic : PeriodicFields (d.firstJet κ e μ) := by
  have H := d.periodic κ e μ
  have L := (d.velocity_law κ e μ).2.1
  refine ⟨?_,?_,?_,?_,H.E,?_⟩
  · intro t x y h
    simp only [firstJet,H.X t x y h,L 0 x y h]
  · intro t x y h
    simp only [firstJet,H.P t x y h,L 0 x y h]
  · intro i t x y h
    simp only [firstJet,H.E i t x y h]
  · intro t x y h
    simp only [firstJet,H.φ t x y h,H.p t x y h]
  · intro t x y h
    simp only [firstJet,H.φ t x y h,H.p t x y h]

theorem firstJet_gauss (he : e≠0) (z : SpaceTime) :
    continuumGauss e (d.firstJet κ e μ) z = 0 := by
  have H : charge ((d.firstJet κ e μ).p z) ((d.firstJet κ e μ).φ z) =
      charge ((d.fields κ e μ).p z) ((d.fields κ e μ).φ z) := by
    simp [firstJet,charge]
    ring
  rw [continuumGauss,H]
  exact d.gauss κ e μ he z

private theorem rate_at_zero {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : SpaceTime → V} (hg : ContDiff ℝ ∞ g) {x : Spatial} {v : V}
    (h : HasDerivAt (fun t => g (t,x)) v 0) : fderiv ℝ g (0,x) timeAxis = v := by
  have H : HasDerivAt (fun s : ℝ => (s,x)) timeAxis 0 :=
    (hasDerivAt_id' 0).prodMk (hasDerivAt_const _ _)
  exact ((hg.differentiable (by simp) (0,x)).hasFDerivAt.comp_hasDerivAt 0 H).unique h

theorem firstJet_rate (x : Spatial) :
    timeField (d.firstJet κ e μ) (0,x) = d.velocity κ e μ (0,x) := by
  let b := d.fields κ e μ
  have H := d.firstJet_smooth κ e μ
  obtain ⟨A,F,E,P⟩ := d.matter_velocity κ e μ (0,x)
  unfold velocity
  generalize h : euler (continuumFlux κ e μ (d.fields κ e μ)) (0,x) = L at *
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_))
  · apply rate_at_zero H.fst.fst (x:=x)
    rw [← h]
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const
      (d.velocity κ e μ (0,x)).1.1).const_add (b.X (0,x))
  · apply rate_at_zero H.fst.snd (x:=x)
    rw [← h]
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const
      (d.velocity κ e μ (0,x)).1.2).const_add (b.P (0,x))
  · rw [A]
    funext i
    apply rate_at_zero (contDiff_pi.mp H.snd.fst.fst i) (x:=x)
    simpa only [one_mul] using! (hasDerivAt_id' (0:ℝ)).mul_const (b.E i (0,x))
  · rw [F]
    apply rate_at_zero H.snd.fst.snd (x:=x)
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const (b.p (0,x))).const_add (b.φ (0,x))
  · rw [E]
    funext i
    exact rate_at_zero (contDiff_pi.mp H.snd.snd.fst i) (x:=x) (hasDerivAt_const 0 (b.E i (0,x)))
  · rw [P]
    apply rate_at_zero H.snd.snd.snd (x:=x)
    have D := ((hasDerivAt_id' (0:ℝ)).smul_const (b.p (0,x))).const_add (b.φ (0,x))
    apply ((hasDerivAt_const 0 (b.p (0,x))).fun_sub
      (((hasDerivAt_id' (0:ℝ)).mul_const (μ^2)).smul D)).congr_deriv
    simp [b,fields]

theorem firstJet_current (he : e≠0) (x : Spatial) :
    longitudinalCurrent e (d.firstJet κ e μ) (0,x) = 0 ∧
    HasDerivAt (fun t => longitudinalCurrent e (d.firstJet κ e μ) (t,x))
      (-deriv (deriv d.B) (x 0)+e^2*d.B (x 0)) 0 := by
  have H := d.firstJet_smooth κ e μ
  exact d.current_rate κ e μ H.snd.fst.snd (contDiff_pi.mp H.snd.fst.fst 0) he
    (d.firstJet_initial κ e μ) (d.firstJet_rate κ e μ) x

#print axioms firstJet_current
end EMKG.Full.Geometry.Charged.SpatialData
