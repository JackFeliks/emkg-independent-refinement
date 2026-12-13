import TimeJetBase

/-! Initial contact is preserved by spatial differentiation. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Set Filter
open scoped ContDiff Topology
set_option maxHeartbeats 1500000
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem Contact.symm {f g : SpaceTime → V} {n : ℕ} (h : Contact n f g) : Contact n g f :=
  fun k hk x => (h k hk x).symm

theorem Contact.trans {f g u : SpaceTime → V} {n : ℕ} (h : Contact n f g) (H : Contact n g u) :
    Contact n f u := fun k hk x => (h k hk x).trans (H k hk x)

theorem Contact.down {f g : SpaceTime → V} {n : ℕ} (h : Contact (n+1) f g) : Contact n f g :=
  fun k hk x => h k (Nat.lt_succ_of_lt hk) x

theorem Contact.dt_eq {f g : SpaceTime → V} {n : ℕ} (h : Contact (n+1) f g) :
    Contact n (dt f) (dt g) := fun k hk x => h (k+1) (Nat.succ_lt_succ hk) x

theorem Contact.start {f g : SpaceTime → V} {n : ℕ} (h : Contact (n+1) f g) (x : Spatial) :
    f (0,x) = g (0,x) := h 0 (Nat.zero_lt_succ _) x

theorem Contact.extend {f g : SpaceTime → V} {n : ℕ} (h : Contact n (dt f) (dt g))
    (eq : ∀ x : Spatial, f (0,x) = g (0,x)) : Contact (n+1) f g := by
  rintro (_|k) hk x
  · exact eq x
  · exact h k (Nat.lt_of_succ_lt_succ hk) x

def dx (f : SpaceTime → V) (i : Axis) (z : SpaceTime) := spatialD f z i

theorem smooth_dx {f : SpaceTime → V} (hf : ContDiff ℝ ∞ f) (i : Axis) :
    ContDiff ℝ ∞ (dx f i) := field_derivative_smooth hf (direction i)

theorem dt_dx {f : SpaceTime → V} (hf : ContDiff ℝ ∞ f) (i : Axis) :
    dt (dx f i) = dx (dt f) i := by
  funext z
  have hd := (contDiff_infty_iff_fderiv.mp hf).2.differentiable (by simp) z
  have he (a b : SpaceTime) :
      fderiv ℝ (fun y => fderiv ℝ f y a) z b = fderiv ℝ (fderiv ℝ f) z b a := by
    let L : (SpaceTime →L[ℝ] V) →L[ℝ] V := ContinuousLinearMap.apply ℝ V a
    exact congrArg (fun D : SpaceTime →L[ℝ] V => D b)
      (L.hasFDerivAt.comp z hd.hasFDerivAt).fderiv
  unfold dt dx spatialD
  rw [he,he]
  exact ((contDiff_infty.mp hf 2).contDiffAt.isSymmSndFDerivAt
    (by norm_num [minSmoothness])).eq _ _

theorem Contact.spatial {f g : SpaceTime → V} {n : ℕ} (h : Contact n f g)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Axis) :
    Contact n (dx f i) (dx g i) := by
  induction n generalizing f g with
  | zero => exact fun _ hk => (Nat.not_lt_zero _ hk).elim
  | succ n ih =>
    apply Contact.extend _ (fun x => spatial_trace hf hg h.start x i)
    rw [dt_dx hf,dt_dx hg]
    exact ih h.dt_eq (smooth_dt hf) (smooth_dt hg)

theorem dt_pi {f : SpaceTime → Axis → V} (hf : ContDiff ℝ ∞ f) :
    dt f = fun z i => dt (fun y => f y i) z := by
  funext z i
  have H := Gowdy.line_derivative hf z timeAxis
  have J := (hasDerivAt_pi.mp H) i
  exact J.unique (Gowdy.line_derivative (contDiff_pi.mp hf i) z timeAxis)

theorem contact_pi {n : ℕ} {f g : SpaceTime → Axis → V} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (h : ∀ i, Contact n (fun z => f z i) (fun z => g z i)) :
    Contact n f g := by
  induction n generalizing f g with
  | zero => exact fun _ hk => (Nat.not_lt_zero _ hk).elim
  | succ n ih =>
    apply Contact.extend _ (fun x => funext fun i => (h i).start x)
    refine ih (smooth_dt hf) (smooth_dt hg) ?_
    intro i
    rw [dt_pi hf,dt_pi hg]
    exact (h i).dt_eq

theorem smooth_spatial {f : SpaceTime → V} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (spatialD f) := contDiff_pi.mpr fun i => smooth_dx hf i

theorem Contact.gradient {f g : SpaceTime → V} {n : ℕ} (h : Contact n f g)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) : Contact n (spatialD f) (spatialD g) :=
  contact_pi (smooth_spatial hf) (smooth_spatial hg) (h.spatial hf hg)

end EMKG.Full.Geometry.Charged.Jets
