import PhysicalFluxSymmetry

noncomputable section
namespace EMKG.Full.MatterSymbol
open Physical Relative Repair.Midpoint Repair.Midpoint.Gauge
open scoped ContDiff
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

private def raise : (OJet →L[ℝ] ℝ) →L[ℝ] OJet := bounded {
  toFun := represent
  map_add' := by
    intro x y
    apply odot_ext
    intro v
    rw [odot_add_left,represent_pair,represent_pair,represent_pair]
    rfl
  map_smul' := by
    intro t x
    apply odot_ext
    intro v
    rw [odot_smul_left,represent_pair,represent_pair]
    rfl }

private theorem spatial_regular {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {u : SpaceTime → H} (hu : ContDiff ℝ ∞ u) (i : Axis) :
    ContDiff ℝ ∞ (fun z => spatialD u z i) :=
  (contDiff_infty_iff_fderiv.mp hu).2.clm_apply contDiff_const

theorem jet_regular (f : Fields) (hf : RegularFields f) : ContDiff ℝ ∞ (fieldJet f) := by
  have Y : ContDiff ℝ ∞ (fun z => spatialD f.X z) :=
    contDiff_pi.mpr (spatial_regular hf.X)
  have D : ContDiff ℝ ∞ (fun z => spatialD f.φ z) :=
    contDiff_pi.mpr (spatial_regular hf.φ)
  have B : ContDiff ℝ ∞ (fun z => fun i j => spatialD (f.A j) z i - spatialD (f.A i) z j) :=
    contDiff_pi.mpr fun i => contDiff_pi.mpr fun j =>
      (spatial_regular (hf.A j) i).sub (spatial_regular (hf.A i) j)
  exact (hf.X.prodMk (hf.P.prodMk (Y.prodMk contDiff_const))).prodMk
    ((hf.φ.prodMk hf.p).prodMk (((contDiff_pi.mpr hf.A).prodMk (contDiff_pi.mpr hf.E)).prodMk
      ((contDiff_const.prodMk D).prodMk B)))

theorem flux_direction (κ e μ : ℝ) (f : Fields) (hf : RegularFields f) (z : SpaceTime) (i : Axis) :
    spatialD (continuumFlux κ e μ f) z i =
      represent (hess (continuumDensity κ e μ) (fieldJet f z) (spatialD (fieldJet f) z i)) := by
  have h : ContDiffAt ℝ 3 (continuumDensity κ e μ) (fieldJet f z) :=
    (continuumDensity_smooth κ e μ f hf z).of_le (WithTop.coe_le_coe.mpr (le_top (a := (3 : ENat))))
  have g : ContDiffAt ℝ 2 (grad (continuumDensity κ e μ)) (fieldJet f z) :=
    h.fderiv_right (by norm_num)
  have p := ((g.differentiableAt (by norm_num)).hasFDerivAt.comp z
    ((jet_regular f hf).differentiable (by simp) z).hasFDerivAt)
  have d := raise.hasFDerivAt.comp z p
  exact congrArg (fun L : SpaceTime →L[ℝ] OJet => L (direction i)) d.fderiv

def axis (i : Axis) : Vec := fun j => if i = j then 1 else 0

def extendedVelocity (g : SpaceTime → OJet) (z : SpaceTime) : Fast :=
  let v := euler g z
  let d := fun i => spatialD g z i
  (v.2.2.2, fun i => (d i).2.1.2, v.2.2.1,
    ![(d 1).2.2.1.2 2 - (d 2).2.2.1.2 1,
      (d 2).2.2.1.2 0 - (d 0).2.2.1.2 2,
      (d 0).2.2.1.2 1 - (d 1).2.2.1.2 0])

def source (g : OJet) : Fast := (-g.2.1.1,0,-g.2.2.1.1,0)

theorem euler_incidence (g : SpaceTime → OJet) (z : SpaceTime) :
    extendedVelocity g z = source (g z) +
      ∑ i, incidence (axis i) (spatialD g z i) := by
  unfold extendedVelocity source incidence euler axis
  dsimp only
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · simp [Fin.sum_univ_three, sub_eq_add_neg]
    abel
  · funext i
    fin_cases i <;> simp [Fin.sum_univ_three]
  · funext i
    simp [Fin.sum_univ_three,sub_eq_add_neg]
    ring
  · funext i
    fin_cases i <;> simp [Fin.sum_univ_three] <;> ring

def project (u : OJet) : Input :=
  let B := u.2.2.2.2
  (u.2.2.1.1,u.2.1.2,u.2.2.2.1.2,u.2.2.1.2,![B 1 2,B 2 0,B 0 1])

def residual (u : OJet) := u - raw (project u)

theorem project_residual (u : OJet) : project (residual u) = 0 := by
  ext <;> simp [project,residual,raw]
  all_goals rename_i i; fin_cases i <;> simp [skewB]

theorem incidence_add (ξ : Vec) (a b : OJet) :
    incidence ξ (a+b) = incidence ξ a + incidence ξ b := by
  unfold incidence
  dsimp only
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · simp [smul_add,Finset.sum_add_distrib]
  · funext i
    simp [smul_add]
  · funext i
    simp [Fin.sum_univ_three]
    ring
  · funext i
    fin_cases i <;> simp <;> ring

def remainder (κ e μ : ℝ) (j : OJet) (ξ : Vec) (u : OJet) : Fast :=
  incidence ξ (represent (hess (continuumDensity κ e μ) j (residual u)))

theorem euler_split (κ e μ : ℝ) (f : Fields) (hf : RegularFields f) (z : SpaceTime) :
    extendedVelocity (continuumFlux κ e μ f) z = source (continuumFlux κ e μ f z) +
      (∑ i, (principal κ e μ (fieldJet f z) (axis i) (project (spatialD (fieldJet f) z i))).2) +
      ∑ i, remainder κ e μ (fieldJet f z) (axis i) (spatialD (fieldJet f) z i) := by
  rw [euler_incidence,add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [flux_direction κ e μ f hf]
  let u := spatialD (fieldJet f) z i
  let H := hess (continuumDensity κ e μ) (fieldJet f z)
  have eq : raise (H u) = raise (H (raw (project u))) + raise (H (residual u)) := by
    rw [← map_add, ← map_add,residual,add_sub_cancel]
  exact (congrArg (incidence (axis i)) eq).trans (incidence_add _ _ _)

#print axioms project_residual
#print axioms euler_split
#print axioms jet_regular
#print axioms flux_direction
#print axioms euler_incidence
end EMKG.Full.MatterSymbol

