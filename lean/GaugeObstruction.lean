import GaugeExample
import HomogeneousLaw

/-! Primary gauge velocities of a genuine variational solution. The
canonical field receives the local momentum derivative without a
spatial integration-by-parts term. -/
noncomputable section
namespace EMKG.Full.Geometry
open Physical Set Filter
open scoped Topology
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 1500000

private def primaryDirection (l : ℝ) (b : Spatial) : OJet :=
  ((0,packInitial ((0:Mat),l,b),0,0),0)

private theorem varyPrimary_line (J : OJet) (r l : ℝ) (b : Spatial) :
    varyPrimary J r l b = J + r • primaryDirection l b := by
  rcases J with ⟨⟨X,P,Y,Z⟩,m⟩
  simp [varyPrimary,primaryDirection]

private theorem primary_pair (g : OJet) (l : ℝ) (b : Spatial) :
    odot g (primaryDirection l b) = ⟪g.1.2.1,packInitial ((0:Mat),l,b)⟫ := by
  simp [odot,primaryDirection,Repair.Midpoint.Gauge.dot]

theorem primary_velocity_pair (κ e μ τ : ℝ) (f : Fields) (hf : RegularFields f)
    (hp : PeriodicFields f) (law : VariationalLaw κ e μ τ f) (t : ℝ) (ht : t ∈ Icc 0 τ)
    (x : Spatial) (k : Mat) (hκ : κ ≠ 0) (hk : k.transpose = k)
    (hP : f.P (t,x) = initialMomentum κ (f.X (t,x)) k) (hβ : shift (f.X (t,x)) = 0)
    (hN : ∀ i, N (spatialD f.X (t,x) i) = 0) (l : ℝ) (b : Spatial) :
    ⟪fderiv ℝ f.X (t,x) timeAxis,packInitial ((0:Mat),l,b)⟫ =
      l*(N (f.X (t,x))^2*(shape (f.X (t,x)) k).trace) +
      ∑ i, b i*(N (f.X (t,x))^2*contractedSpatialGamma (f.X (t,x)) (spatialD f.X (t,x)) i) := by
  let z : SpaceTime := (t,x)
  let J := fieldJet f z
  let L := fderiv ℝ (continuumDensity κ e μ) J
  let g := continuumFlux κ e μ f z
  have E := ((variational_iff κ e μ f hf hp τ).mp law) t ht x
  have X : fderiv ℝ f.X z timeAxis = g.1.2.1 := congrArg (fun p : CanonicalPoint => p.1.1) E
  have D := initial_gauge_variation κ e μ J k hκ (hf.det z) hk hP hβ hN l b
  simp_rw [varyPrimary_line] at D
  have F := homogeneous_line_change _ J (primaryDirection l b)
    ((continuumDensity_smooth κ e μ f hf z).differentiableAt (by simp))
  have p := represent_pair L (primaryDirection l b)
  rw [primary_pair] at p
  calc
    _ = ⟪g.1.2.1,packInitial ((0:Mat),l,b)⟫ := congrArg (fun v => ⟪v,packInitial ((0:Mat),l,b)⟫) X
    _ = _ := p.trans (F.unique D)

private theorem pack_shift (i : Axis) :
    packInitial ((0:Mat),0,Pi.single i 1) = EuclideanSpace.single (⟨i.val+7,by omega⟩ : Fin 10) (1:ℝ) := by
  ext j
  fin_cases i <;> fin_cases j <;>
    norm_num [packInitial,bounded,PiLp.single_apply,Pi.single_apply] <;> decide

theorem variational_shift_velocity (κ e μ τ : ℝ) (f : Fields) (hf : RegularFields f)
    (hp : PeriodicFields f) (law : VariationalLaw κ e μ τ f) (t : ℝ) (ht : t ∈ Icc 0 τ)
    (x : Spatial) (k : Mat) (hκ : κ ≠ 0) (hk : k.transpose = k)
    (hP : f.P (t,x) = initialMomentum κ (f.X (t,x)) k) (hβ : shift (f.X (t,x)) = 0)
    (hN : ∀ i, N (spatialD f.X (t,x) i) = 0) (i : Axis) :
    HasDerivAt (fun s => shift (f.X (s,x)) i)
      (N (f.X (t,x))^2 * contractedSpatialGamma (f.X (t,x)) (spatialD f.X (t,x)) i) t := by
  have P := primary_velocity_pair κ e μ τ f hf hp law t ht x k hκ hk hP hβ hN 0 (Pi.single i 1)
  rw [pack_shift,EuclideanSpace.inner_single_right] at P
  simp [Pi.single_apply,ite_mul] at P
  let L : V →L[ℝ] ℝ := EuclideanSpace.proj (⟨i.val+7,by omega⟩ : Fin 10)
  have line : HasDerivAt (fun s : ℝ => (s,x)) timeAxis t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t x)
  exact (L.hasFDerivAt.comp_hasDerivAt t (((hf.X.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t line)).congr_deriv P

private theorem congr_spatial_slice {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : SpaceTime → F} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (t : ℝ) (same : ∀ x, f (t,x) = g (t,x)) (x : Spatial) (i : Axis) :
    spatialD f (t,x) i = spatialD g (t,x) i := by
  let L : ℝ → SpaceTime := fun r => ((t,x) : SpaceTime) + r • direction i
  have line : HasDerivAt L (direction i) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (direction i)).const_add (t,x)
  have he : L 0=(t,x) := by simp [L]
  have F := (hf (t,x)).hasFDerivAt.comp_hasDerivAt_of_eq 0 line he.symm
  have G := (hg (t,x)).hasFDerivAt.comp_hasDerivAt_of_eq 0 line he.symm
  have E : f ∘ L = g ∘ L := by
    funext r
    change f (t+r*0,x+r • Pi.single i 1) = g (t+r*0,x+r • Pi.single i 1)
    simpa using same (x+r • Pi.single i 1)
  exact (E ▸ F).unique G

private theorem positive_right {f : ℝ → ℝ} {a : ℝ} (hd : HasDerivAt f a 0) (ha : 0 < a) (h0 : f 0=0) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < f s := by
  have h := hd.tendsto_slope.mono_left (nhdsWithin_mono 0 (show Ioi (0:ℝ) ⊆ {0}ᶜ from
    fun x hx => ne_of_gt hx))
  filter_upwards [h.eventually (Ioi_mem_nhds ha), self_mem_nhdsWithin] with s hpos hs
  have hs' : 0 < s := hs
  change 0 < slope f 0 s at hpos
  rw [slope_def_field,h0,sub_zero,sub_zero] at hpos
  simpa only [zero_mul] using (lt_div_iff₀ hs').mp hpos

namespace GaugeExample

/-- Only the configuration on the initial slice and the momentum at the
origin are fixed. Their extension away from the slice is unrestricted. -/
theorem development_shift_derivative (κ e μ τ : ℝ) (hκ : κ ≠ 0) (hτ : 0 ≤ τ)
    (f : Fields) (hf : RegularFields f) (hp : PeriodicFields f) (law : VariationalLaw κ e μ τ f)
    (hx : ∀ x : Spatial, f.X (0,x)=config (0,x)) (hP : f.P (0,0)=0) :
    HasDerivAt (fun s : ℝ => shift (f.X (s,0)) 0) (1/8) 0 := by
  have x0 := hx 0
  have hk : initialMomentum κ (f.X (0,0)) (0:Mat) = 0 := by
    simp [initialMomentum,admPi,shape]
    exact packInitial.map_zero
  have zshift : shift (f.X (0,0)) = 0 := by rw [x0,config,shift_packInitial]
  have n (x : Spatial) : N (f.X (0,x))=1 := by rw [hx,config,N_packInitial]
  have spatial : spatialD f.X (0,0) = spatialD config (0,0) := funext
    (congr_spatial_slice (hf.X.differentiable (by simp)) (config_smooth.differentiable (by simp)) 0 hx 0)
  have D := variational_shift_velocity κ e μ τ f hf hp law 0 ⟨le_rfl,hτ⟩ 0 0 hκ (by simp)
    (hP.trans hk.symm) zshift (constant_lapse_spatial f.X hf.X 0 1 n 0) 0
  rw [n,one_pow,one_mul,x0,spatial] at D
  exact D.congr_deriv origin_source

/-- The first coordinate shift is strictly positive at the spatial origin
for all sufficiently small future times in every regular periodic
variational development of these data. -/
theorem development_leaves_zero_shift (κ e μ τ : ℝ) (hκ : κ ≠ 0) (hτ : 0 ≤ τ)
    (f : Fields) (hf : RegularFields f) (hp : PeriodicFields f) (law : VariationalLaw κ e μ τ f)
    (hx : ∀ x : Spatial, f.X (0,x)=config (0,x)) (hP : f.P (0,0)=0) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < shift (f.X (s,0)) 0 := by
  apply positive_right (development_shift_derivative κ e μ τ hκ hτ f hf hp law hx hP) (by norm_num)
  rw [hx,config,shift_packInitial]; rfl

theorem static_fails_variational (κ e μ τ : ℝ) (hκ : κ ≠ 0) (hτ : 0 ≤ τ) :
    ¬ VariationalLaw κ e μ τ fields := by
  intro law
  have v := development_shift_derivative κ e μ τ hκ hτ fields fields_regular fields_periodic law
    (fun _ => rfl) rfl
  have id : (fun s : ℝ => shift (fields.X (s,0)) 0) = fun _ => 0 := by
    funext s
    simp [fields,config]
  rw [id] at v
  have H := v.unique (hasDerivAt_const (0:ℝ) (0:ℝ))
  norm_num at H

#print axioms development_shift_derivative
#print axioms development_leaves_zero_shift
#print axioms static_fails_variational
end GaugeExample
#print axioms primary_velocity_pair
#print axioms variational_shift_velocity
end EMKG.Full.Geometry
