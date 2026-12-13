import WaveEnergyIdentity
import WaveEnergyCoercivity

/-! The four-component wave energy on a periodic spatial slice.
Only the sum over components is closed under the assumed source estimate. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical Finset
open scoped Matrix ContDiff
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 24576

open ConstraintContact Set Filter
open scoped Topology
namespace WaveEnergy
variable {f : Fields} {T : ℝ} {u v : Scalar}


def total (f : Fields) : Scalar := fun z => ∑ a, energy f (prim f a) z

def current (f : Fields) (i : Axis) : Scalar := fun z => ∑ a, curr f (prim f a) i z

theorem test_sum {ι : Type} [Fintype ι] (g : ι → Scalar) (h : ∀ i, Test (g i)) :
    Test (fun z => ∑ i, g i z) :=
  test (ContDiff.sum (s:=univ) fun i _ => (h i).left) (fun t x y hxy =>
    Finset.sum_congr rfl fun i _ => (h i).periodic trivial t x y hxy)

theorem dt_total (hf : RegularFields f) (hp : PeriodicFields f) (z : SpaceTime) :
    dt (total f) z = ∑ a, dt (energy f (prim f a)) z := by
  have E a := energy_test hf hp (prim_test hf hp a)
  exact (Gowdy.line_derivative (ContDiff.sum (s:=univ) fun a _ => (E a).left) z timeAxis).unique
    (HasDerivAt.fun_sum (u:=univ) fun a _ => Gowdy.line_derivative (E a).left z timeAxis)

theorem dx_current_sum (hf : RegularFields f) (hp : PeriodicFields f) (i : Axis) (z : SpaceTime) :
    dx (current f i) i z = ∑ a, dx (curr f (prim f a) i) i z := by
  have F a := curr_test hf hp (prim_test hf hp a) i
  exact (Gowdy.line_derivative (ContDiff.sum (s:=univ) fun a _ => (F a).left) z (direction i)).unique
    (HasDerivAt.fun_sum (u:=univ) fun a _ => Gowdy.line_derivative (F a).left z (direction i))

theorem total_bound (hf : RegularFields f) (hp : PeriodicFields f)
    (pd : ∀ t ∈ Icc 0 T, ∀ x ∈ cube, (q (f.X (t,x))).PosDef)
    (B : WaveBound f T) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc 0 T, ∀ x ∈ cube,
      dt (total f) (t,x) - (∑ i, dx (current f i) i (t,x)) ≤ K * total f (t,x) := by
  obtain ⟨C,_,hb⟩ := B
  obtain ⟨K,hK,P⟩ := rate_bound hf hp pd C
  refine ⟨K,hK,?_⟩
  intro t ht x hx
  let z := (t,x)
  let W := fun a => state f (prim f a) z
  have R (a) : dt (energy f (prim f a)) z - (∑ i, dx (curr f (prim f a) i) i z) ≤
      lower f z (W a) + (W a).2.1^2 + C * sizeSq f z := by
    rw [balance hf hp (prim_test hf hp a)]
    change lower f z (W a) + 2 * (W a).2.1 * wave f (prim f a) z ≤ _
    have H : (wave f (prim f a) z)^2 ≤ C * sizeSq f z := hb t ht x hx a
    linarith only [sq_nonneg ((W a).2.1 - wave f (prim f a) z),H]
  simp only [dt_total hf hp,dx_current_sum hf hp]
  rw [sum_comm (f:=fun i a => dx (curr f (prim f a) i) i (t,x)),← sum_sub_distrib]
  refine (Finset.sum_le_sum (fun a _ => R a)).trans ?_
  have S : sizeSq f z = ∑ a, size (W a) := rfl
  calc
    _ = ∑ a, rate f C z (W a) := by
      rw [S,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
      simp only [rate,sum_add_distrib,← Finset.mul_sum]
    _ ≤ ∑ a, K * form f z (W a) := Finset.sum_le_sum fun a _ => P t ht x hx (W a)
    _ = K * total f (t,x) := by rw [← Finset.mul_sum]; rfl

theorem total_zero (hf : RegularFields f) (hp : PeriodicFields f)
    (pd : ∀ t ∈ Icc 0 T, ∀ x ∈ cube, (q (f.X (t,x))).PosDef)
    (init : ∀ a, ∀ x : Spatial, prim f a (0,x)=0 ∧ adv f (prim f a) (0,x)=0)
    (B : WaveBound f T) :
    ∀ t ∈ Icc 0 T, ∀ x : Spatial, ∀ a, state f (prim f a) (t,x) = 0 := by
  have E : Test (total f) := test_sum _ fun a => energy_test hf hp (prim_test hf hp a)
  have F (i) : Test (current f i) := test_sum _ fun a => curr_test hf hp (prim_test hf hp a) i
  obtain ⟨_,_,bound⟩ := total_bound hf hp pd B
  have I (x) : total f (0,x) = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    have Z (i) : dx (prim f a) i (0,x) = 0 := by
      have D := spatial_trace (prim_test hf hp a).left (contDiff_const (c:=(0:ℝ)))
        (t:=0) (fun y => (init a y).1) x i
      simpa [dx,spatialD] using D
    simp [energy,form,state,(init a x).1,(init a x).2,Z]
  have PD (t) (ht : t ∈ Icc 0 T) (x) : (q (f.X (t,x))).PosDef := by
    obtain ⟨y,hy,hxy⟩ := periodic_representative x
    rw [hp.X t x y hxy]
    exact pd t ht y hy
  have P (t) (ht : t ∈ Icc 0 T) (x) (a) : 0 ≤ energy f (prim f a) (t,x) := by
    by_cases h : state f (prim f a) (t,x) = 0
    · simp [energy,h,form]
    exact (form_pos hf (PD t ht x) _ h).le
  have Z := periodic_zero E F bound I (fun t ht x => Finset.sum_nonneg fun a _ => P t ht x a)
  intro t ht x a
  have A : energy f (prim f a) (t,x) ≤ total f (t,x) :=
    Finset.single_le_sum (fun b _ => P t ht x b) (mem_univ a)
  rw [Z t ht x] at A
  exact by_contra fun h => (form_pos hf (PD t ht x) _ h).not_ge A

end WaveEnergy

theorem wave_unique {T : ℝ} {f : Fields} (_ht : 0 < T)
    (hf : RegularFields f) (hp : PeriodicFields f)
    (pd : ∀ t ∈ Icc 0 T, ∀ x ∈ cube, (q (f.X (t,x))).PosDef)
    (init : ∀ a, ∀ x : Spatial, prim f a (0,x)=0 ∧ adv f (prim f a) (0,x)=0)
    (B : WaveBound f T) :
    ∀ t ∈ Icc 0 T, ∀ x : Spatial, primaryZero f (t,x) := by
  have H := WaveEnergy.total_zero hf hp pd init B
  intro t h x
  have A (a) : prim f a (t,x) = 0 := congrArg Prod.fst (H t h x a)
  exact ⟨A none, fun i => A (some i)⟩

#print axioms WaveEnergy.total_bound
#print axioms wave_unique
end EMKG.Full.Geometry.Charged.Jets.ADM
