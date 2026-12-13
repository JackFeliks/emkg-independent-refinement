import WaveBase
import GaugeCovCalc

/-! Material derivative calculus on a closed time interval. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

open Set Finset Filter
variable {κ e μ T : ℝ} {f : Fields} {u v c : Scalar}


theorem Lower.neg (hu : Lower f u) : Lower f (fun z => -u z) := by
  simpa only [neg_one_mul] using Lower.mul (contDiff_const (c:=(-1:ℝ))) hu

theorem Lower.sub (hu : Lower f u) (hv : Lower f v) : Lower f (fun z => u z - v z) := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

theorem Lower.sum {w : Axis → Scalar} (h : ∀ i, Lower f (w i)) :
    Lower f (fun z => ∑ i, w i z) := by
  simp only [Fin.sum_univ_three]
  exact ((h 0).add (h 1)).add (h 2)

def LowerOn (f : Fields) (T : ℝ) (u : Scalar) : Prop :=
  ∃ r, Lower f r ∧ ∀ t ∈ Icc 0 T, ∀ x : Spatial, u (t,x)=r (t,x)

theorem Lower.slab (hu : Lower f u) : LowerOn f T u := ⟨_,hu,fun _ _ _ => rfl⟩

theorem LowerOn.congr (hu : LowerOn f T u)
    (e : ∀ t ∈ Icc 0 T, ∀ x : Spatial, v (t,x)=u (t,x)) : LowerOn f T v := by
  obtain ⟨r,h,E⟩ := hu
  exact ⟨r,h,fun t ht x => (e t ht x).trans (E t ht x)⟩

theorem LowerOn.add (hu : LowerOn f T u) (hv : LowerOn f T v) :
    LowerOn f T (fun z => u z+v z) := by
  obtain ⟨_,h,E⟩ := hu
  obtain ⟨_,k,F⟩ := hv
  exact ⟨_,h.add k,fun t ht x => congrArg₂ (· + ·) (E t ht x) (F t ht x)⟩

theorem LowerOn.sub (hu : LowerOn f T u) (hv : LowerOn f T v) :
    LowerOn f T (fun z => u z-v z) := by
  obtain ⟨_,h,E⟩ := hu
  obtain ⟨_,k,F⟩ := hv
  exact ⟨_,h.sub k,fun t ht x => congrArg₂ (· - ·) (E t ht x) (F t ht x)⟩

theorem LowerOn.mul (hc : ContDiff ℝ ∞ c) (hu : LowerOn f T u) :
    LowerOn f T (fun z => c z*u z) := by
  obtain ⟨_,h,E⟩ := hu
  exact ⟨_,Lower.mul hc h,fun t ht x => congrArg (c (t,x) * ·) (E t ht x)⟩

theorem LowerOn.sum {w : Axis → Scalar} (h : ∀ i, LowerOn f T (w i)) :
    LowerOn f T (fun z => ∑ i, w i z) := by
  simp only [Fin.sum_univ_three]
  exact ((h 0).add (h 1)).add (h 2)

namespace WCalc
theorem smooth (hf : RegularFields f) (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (adv f u) :=
  (smooth_dt hu).sub (ContDiff.sum (s:=univ) fun i _ =>
    (beta_smooth hf i).mul (smooth_dx hu i))

theorem slab (hT : 0 < T) (hf : RegularFields f)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (h : ∀ t ∈ Icc 0 T, ∀ x : Spatial, u (t,x)=v (t,x)) :
    ∀ t ∈ Icc 0 T, ∀ x : Spatial, adv f u (t,x)=adv f v (t,x) := by
  intro t ht x
  have C : IsClosed {s : ℝ | adv f u (s,x) = adv f v (s,x)} :=
    isClosed_eq ((smooth hf hu).continuous.comp (continuous_id.prodMk continuous_const))
      ((smooth hf hv).continuous.comp (continuous_id.prodMk continuous_const))
  have D : Ioo (0:ℝ) T ⊆ {s : ℝ | adv f u (s,x) = adv f v (s,x)} := by
    intro s hs
    have H : u =ᶠ[𝓝 (s,x)] v := by
      have P : Tendsto (Prod.fst : SpaceTime → ℝ) (𝓝 (s,x)) (𝓝 s) :=
        continuous_fst.continuousAt
      filter_upwards [P (isOpen_Ioo.mem_nhds hs)] with z hz
      exact h z.1 (Ioo_subset_Icc_self hz) z.2
    change adv f u (s,x) = adv f v (s,x)
    simp only [adv,dt,dx,spatialD,H.fderiv_eq (𝕜 := ℝ)]
  exact closure_minimal D C (show t ∈ closure (Ioo 0 T) by rwa [closure_Ioo hT.ne])

theorem sum (f : Fields) (w : Axis → Scalar) (h : ∀ i, ContDiff ℝ ∞ (w i)) (z : SpaceTime) :
    adv f (fun p => ∑ i, w i p) z = ∑ i, adv f (w i) z := by
  simp only [adv,RateM.dt_sum w h,Cov.xsum w h,mul_sum,sum_sub_distrib]
  rw [sum_comm (f:=fun i j => beta f i z * dx (w j) i z)]

theorem mul (f : Fields) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (z : SpaceTime) :
    adv f (fun p => u p*v p) z = adv f u z*v z + u z*adv f v z := by
  simp only [adv,RateM.dt_mul hu hv,product_dx hu hv,mul_add,sum_add_distrib,
    sub_mul,mul_sub,mul_sum,sum_mul,mul_assoc,mul_left_comm (u z) (beta f _ z)]
  ring

theorem add (f : Fields) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (z : SpaceTime) :
    adv f (fun p => u p+v p) z = adv f u z + adv f v z := by
  have E : dt (fun p => u p+v p) z = dt u z + dt v z :=
    (Gowdy.line_derivative (hu.add hv) z timeAxis).unique
      ((Gowdy.line_derivative hu z timeAxis).fun_add (Gowdy.line_derivative hv z timeAxis))
  simp only [adv,E,sum_dx hu hv,mul_add,sum_add_distrib]
  ring

theorem sub (f : Fields) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (z : SpaceTime) :
    adv f (fun p => u p-v p) z = adv f u z - adv f v z := by
  simp only [adv,RateM.dt_sub hu hv,RicciCalc.derivative_sub hu hv,mul_sub,sum_sub_distrib]
  ring

theorem comm (hf : RegularFields f) (hu : ContDiff ℝ ∞ u) (a : Axis) (z : SpaceTime) :
    adv f (dx u a) z = dx (adv f u) a z + ∑ i, dx (beta f i) a z * dx u i z := by
  have h (i) := (beta_smooth hf i).mul (smooth_dx hu i)
  unfold adv
  rw [dt_dx hu,RicciCalc.derivative_sub (smooth_dt hu)
    (ContDiff.sum (s:=univ) fun i _ => h i),Cov.xsum _ h]
  simp only [fun i => product_dx (beta_smooth hf i) (smooth_dx hu i),sum_add_distrib,
    fun i => Cov.comm hu i a]
  ring

end WCalc
#print axioms WCalc.comm
end EMKG.Full.Geometry.Charged.Jets.ADM
