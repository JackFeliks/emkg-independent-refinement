import TimeJetAnalytic
import TimeJetRegular

/-! Gluing local convergent Taylor expansions at the initial torus.
Each expansion prescribes time derivatives at time zero throughout a
spatial neighbourhood. The identity principle supplies agreement on
overlaps. Periodic continuation and compactness give one common strip. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 180000

def SeriesPatches (a : ℕ → Spatial → CanonicalPoint) : Prop :=
  ∀ x ∈ cube, ∃ p : FormalMultilinearSeries ℝ SpaceTime CanonicalPoint, 0 < p.radius ∧
    ∀ᶠ y in 𝓝 x, ∀ n : ℕ, iteratedDeriv n (fun t : ℝ => p.sum (t,y-x)) 0 = a n y

namespace Patch
variable {a : ℕ → Spatial → CanonicalPoint}

def Represents (b : ℕ → CanonicalPoint) (t : ℝ) (w : CanonicalPoint) : Prop :=
  ∃ (r : ℝ) (F : ℝ → CanonicalPoint), 0 < r ∧ t ∈ ball 0 r ∧
    AnalyticOnNhd ℝ F (ball 0 r) ∧ (∀ n, iteratedDeriv n F 0 = b n) ∧ F t = w

theorem unique {b : ℕ → CanonicalPoint} {t : ℝ} {w v : CanonicalPoint}
    (hw : Represents b t w) (hv : Represents b t v) : w = v := by
  obtain ⟨r,F,hr,ht,hF,cf,rfl⟩ := hw
  obtain ⟨s,G,hs,hu,hG,cg,rfl⟩ := hv
  let I := ball (0:ℝ) r ∩ ball 0 s
  have H : AnalyticOnNhd ℝ (F - G) I :=
    (hF.mono inter_subset_left).sub (hG.mono inter_subset_right)
  have hc : Convex ℝ I := (convex_ball _ _).inter (convex_ball _ _)
  have z : (0:ℝ) ∈ I := ⟨mem_ball_self hr,mem_ball_self hs⟩
  have Z (n : ℕ) : iteratedDeriv n (F - G) 0 = 0 := by
    rw [iteratedDeriv_sub (hF _ z.1).contDiffAt (hG _ z.2).contDiffAt,cf,cg,sub_self]
  exact sub_eq_zero.mp (analytic_flat_zero hc.isPreconnected z H Z ⟨ht,hu⟩)

open Classical in
def value (b : ℕ → CanonicalPoint) (t : ℝ) : CanonicalPoint :=
  if h : ∃ w, Represents b t w then h.choose else 0

theorem value_eq {b : ℕ → CanonicalPoint} {t : ℝ} {w : CanonicalPoint}
    (h : Represents b t w) : value b t = w := by
  have H : ∃ v, Represents b t v := ⟨w,h⟩
  rw [value,dif_pos H]
  exact unique H.choose_spec h

def glued (a : ℕ → Spatial → CanonicalPoint) (z : SpaceTime) :=
  value (fun n => a n z.2) z.1

theorem periodic (hp : ∀ n, FieldPeriodic (fun z : SpaceTime => a n z.2)) :
    FieldPeriodic (glued a) := by
  intro t x y hxy
  have H : (fun n => a n x) = fun n => a n y := funext fun n => hp n t x y hxy
  change value (fun n => a n x) t = value (fun n => a n y) t
  rw [H]

theorem local_eq {x : Spatial} {F : SpaceTime → CanonicalPoint}
    (ha : AnalyticAt ℝ F (0,x))
    (h : ∀ᶠ y in 𝓝 x, ∀ n, iteratedDeriv n (fun t : ℝ => F (t,y)) 0 = a n y) :
    glued a =ᶠ[𝓝 (0,x)] F := by
  obtain ⟨I,hI,U,hU,inc⟩ := mem_nhds_prod_iff.mp
    ((isOpen_analyticAt ℝ F).mem_nhds ha)
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hI
  have M : ball (0:ℝ) r ×ˢ (U ∩ {y | ∀ n, iteratedDeriv n (fun t : ℝ => F (t,y)) 0 = a n y})
      ∈ 𝓝 (0,x) :=
    mem_nhds_prod_iff.mpr ⟨_,ball_mem_nhds _ hr,_,inter_mem hU h,Subset.rfl⟩
  filter_upwards [M] with z hz
  obtain ⟨t,y⟩ := z
  exact value_eq ⟨r,fun s => F (s,y),hr,hz.1,fun s hs =>
    AnalyticAt.comp (f:=fun u : ℝ => (u,y))
      (show AnalyticAt ℝ F (s,y) from inc ⟨hsub hs,hz.2.1⟩)
      (show ContDiffAt ℝ ω (fun u : ℝ => (u,y)) s from
        contDiffAt_id.prodMk contDiffAt_const).analyticAt,hz.2.2,rfl⟩

theorem initial (h : SeriesPatches a) {x : Spatial} (hx : x ∈ cube) :
    AnalyticAt ℝ (glued a) (0,x) ∧
      ∀ n, iteratedDeriv n (fun t => glued a (t,x)) 0 = a n x := by
  obtain ⟨p,hr,C⟩ := h x hx
  let q := fun z : SpaceTime => (z.1,z.2 - x)
  have q0 : q (0,x) = 0 := Prod.ext rfl (sub_self x)
  have A : AnalyticAt ℝ (p.sum ∘ q) (0,x) := by
    apply AnalyticAt.comp
    · exact p.analyticOnNhd _ (q0.symm ▸ mem_eball_self hr)
    · exact (show ContDiffAt ℝ ω q (0,x) from
        contDiffAt_fst.prodMk (contDiffAt_snd.sub contDiffAt_const)).analyticAt
  have E := local_eq (a:=a) A C
  have H : Tendsto (fun t : ℝ => (t,x)) (𝓝 0) (𝓝 (0,x)) :=
    (continuous_id.prodMk continuous_const).continuousAt
  exact ⟨A.congr E.symm,fun n => ((E.comp_tendsto H).iteratedDeriv n).self_of_nhds.trans
    (C.self_of_nhds n)⟩

/-- Transport the joint analytic germ from a compact set of representatives
to every lift. Both the temporal neighbourhood and the spatial neighbourhood
may vary with the representative. -/
theorem analytic_strip (hp : ∀ n, FieldPeriodic (fun z : SpaceTime => a n z.2))
    (h : SeriesPatches a) :
    ∃ r > 0, ∀ t ∈ ball (0:ℝ) r, ∀ x : Spatial, AnalyticAt ℝ (glued a) (t,x) := by
  have incl : ({0} : Set ℝ) ×ˢ cube ⊆ {z | AnalyticAt ℝ (glued a) z} := by
    rintro ⟨t,x⟩ ⟨(rfl : t = 0),hx⟩
    exact (initial h hx).1
  obtain ⟨I,U,hI,_,hi,hu,inc⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc
    (isOpen_analyticAt ℝ (glued a)) incl
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (hI.mem_nhds (singleton_subset_iff.mp hi))
  refine ⟨r,hr,?_⟩
  intro t ht x
  obtain ⟨y,hy,hxy⟩ := periodic_representative x
  have A : AnalyticAt ℝ (glued a) (t,y) := inc ⟨hsub ht,hu hy⟩
  let L : SpaceTime → SpaceTime := fun z => (t,y) + (z - (t,x))
  have HL : L (t,x) = (t,y) := by simp [L]
  have B : ContDiffAt ℝ ω L (t,x) := contDiffAt_const.add (contDiffAt_id.sub contDiffAt_const)
  have E : glued a ∘ L = glued a := by
    funext z
    have H := field_shift_periodic (periodic hp) (z - (t,x)) t x y hxy
    simpa only [Function.comp_apply,L,add_sub_cancel] using H.symm
  exact E ▸ (AnalyticAt.comp_of_eq A B.analyticAt HL)

theorem slice_D {v : SpaceTime → CanonicalPoint} (hs : ContDiff ℝ ∞ v) (x : Spatial) (n : ℕ) :
    iteratedDeriv n (fun t => v (t,x)) = fun t => D n v (t,x) := by
  induction n generalizing v with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ k ih =>
    have H : deriv (fun t => v (t,x)) = fun t => dt v (t,x) := by
      funext t
      have A : HasDerivAt (fun r : ℝ => v (r,x)) (dt v (t,x)) t :=
        (hs.differentiable (by simp) (t,x)).hasFDerivAt.comp_hasDerivAt t
          ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
      exact A.deriv
    rw [iteratedDeriv_succ',H]
    exact ih (smooth_dt hs)

end Patch

/-- Only the convergence and initial traces of the local power series are
assumed. The realization is analytic near the initial slice, and a smooth
time cutoff leaves its entire germ unchanged. -/
theorem realize_patches {a : ℕ → Spatial → CanonicalPoint}
    (hp : ∀ n, FieldPeriodic (fun z : SpaceTime => a n z.2))
    (h : SeriesPatches a) :
    ∃ v : SpaceTime → CanonicalPoint, ContDiff ℝ ∞ v ∧ FieldPeriodic v ∧
      (∀ x ∈ cube, AnalyticAt ℝ v (0,x)) ∧ ∀ n x, D n v (0,x) = a n x := by
  obtain ⟨r,hr,H⟩ := Patch.analytic_strip hp h
  have sub : Icc (0:ℝ) 0 ⊆ ball 0 r := by
    rw [Icc_self,singleton_subset_iff]
    exact mem_ball_self hr
  obtain ⟨q,hq,hb,eq⟩ := time_cutoff (ball (0:ℝ) r) 0 le_rfl isOpen_ball (convex_ball _ _) sub
  let L := fun z : SpaceTime => (q z.1,z.2)
  let v := Patch.glued a ∘ L
  have hs : ContDiff ℝ ∞ v := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    have d : ContDiff ℝ ∞ L := (hq.comp contDiff_fst).prodMk contDiff_snd
    exact (H _ (hb z.1) z.2).contDiffAt.comp z d.contDiffAt
  have pp := Patch.periodic hp
  have vp : FieldPeriodic v := fun t x y hxy => pp (q t) x y hxy
  have germ : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x, v (t,x) = Patch.glued a (t,x) := by
    filter_upwards [eq 0 ⟨le_rfl,le_rfl⟩] with t ht x
    change Patch.glued a (q t,x) = Patch.glued a (t,x)
    rw [ht]
  refine ⟨v,hs,vp,?_,?_⟩
  · intro x hx
    apply (Patch.initial h hx).1.congr
    have F : Tendsto (Prod.fst : SpaceTime → ℝ) (𝓝 (0,x)) (𝓝 0) := continuous_fst.continuousAt
    filter_upwards [F.eventually germ] with z hz
    exact (hz z.2).symm
  · intro n x
    obtain ⟨y,hy,hxy⟩ := periodic_representative x
    have E : (fun t => v (t,x)) =ᶠ[𝓝 (0:ℝ)] fun t => Patch.glued a (t,y) := by
      filter_upwards [germ] with t ht
      exact (ht x).trans (pp t x y hxy)
    have A := (E.iteratedDeriv n).self_of_nhds
    rw [Patch.slice_D hs] at A
    exact A.trans (((Patch.initial h hy).2 n).trans (hp n 0 x y hxy).symm)

#print axioms realize_patches
end EMKG.Full.Geometry.Charged.Jets
