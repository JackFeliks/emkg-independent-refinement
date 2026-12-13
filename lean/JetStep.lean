import StagePower

/-! Affine observations commute with the midpoint. The estimates never
use the grid-dependent operator norm of the observation map. -/

noncomputable section
namespace EMKG.Full.PositiveStep
open Relative
open Repair.Midpoint (mid)
open Repair.Midpoint.Gauge (Shifts)

set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

variable {G : Type} [Fintype G] (T : Shifts G) (h : ℝ)

def jetPair (x u : Phase G) (i : G) : Jet × Jet :=
  (slots (base h) (J T h) x i, slots (base h) (J T h) u i)

theorem jetPair_mid (x y u v : Phase G) (i : G) :
    jetPair T h (mid y x) (mid v u) i =
      jetPair T h x u i + (1/2:ℝ) • (jetPair T h y v i - jetPair T h x u i) := by
  have algebra {E : Type} [AddCommGroup E] [Module ℝ E] (o p q : E) :
      o + (1/2:ℝ) • (q+p) = o+p + (1/2:ℝ) • ((o+q)-(o+p)) := by module
  have one (p q : Phase G) : slots (base h) (J T h) (mid q p) i =
      slots (base h) (J T h) p i +
        (1/2:ℝ) • (slots (base h) (J T h) q i - slots (base h) (J T h) p i) := by
    unfold slots mid
    rw [map_smul, map_add]
    exact algebra _ _ _
  exact Prod.ext (one x y) (one u v)

theorem jetPair_step (x y u v a d : Phase G) (k : ℝ) (i : G)
    (hy : y-x = k • a) (hv : v-u = k • d) :
    jetPair T h y v i - jetPair T h x u i = k • (J T h i a, J T h i d) := by
  have one (p q w : Phase G) (hp : q-p = k • w) :
      slots (base h) (J T h) q i - slots (base h) (J T h) p i = k • J T h i w := by
    unfold slots
    rw [add_sub_add_left_eq_sub, ← (J T h i).map_sub, hp, map_smul]
  exact Prod.ext (one x y a hy) (one u v d hv)

theorem defect_mid_half (x y u v : Phase G) :
    defectSq T h (mid y x - mid v u) ≤
      (defectSq T h (x-u) + defectSq T h (y-v)) / 2 := by
  have he : mid y x - mid v u = (1/2:ℝ) • ((x-u)+(y-v)) := by
    have algebra {E : Type} [AddCommGroup E] (p q r s : E) :
        (q+p)-(s+r) = (p-r)+(q-s) := by abel
    unfold mid
    rw [← smul_sub, algebra]
  rw [he]
  unfold defectSq mass
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_le_sum ?_
  intro i _
  have algebra {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p q : E) :
      ‖(1/2:ℝ) • (p+q)‖^2 ≤ (‖p‖^2 + ‖q‖^2) / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    have hb := mul_le_mul_of_nonneg_left (norm_add_le p q) (by norm_num : (0:ℝ) ≤ 1/2)
    apply (pow_le_pow_left₀ (by positivity) hb 2).trans
    nlinarith only [sq_nonneg (‖p‖ - ‖q‖)]
  rw [map_smul, map_add]
  exact algebra _ _

theorem defect_mid (x y u v : Phase G) :
    defectSq T h (mid y x - mid v u) ≤ defectSq T h (x-u) + defectSq T h (y-v) := by
  exact (defect_mid_half T h x y u v).trans
    (half_le_self (add_nonneg (obs_nonneg T h _) (obs_nonneg T h _)))

theorem inside_mid (U : Region) (x y : Phase G)
    (hx : Inside T h U x) (hy : Inside T h U y) : Inside T h U (mid y x) := by
  intro i
  have he : slots (base h) (J T h) (mid y x) i =
      (1/2:ℝ) • slots (base h) (J T h) x i + (1/2:ℝ) • slots (base h) (J T h) y i := by
    have algebra {E : Type} [AddCommGroup E] [Module ℝ E] (o p q : E) :
        o + (1/2:ℝ) • (q+p) = (1/2:ℝ) • (o+p) + (1/2:ℝ) • (o+q) := by module
    unfold slots mid
    rw [map_smul, map_add]
    exact algebra _ _ _
  rw [he]
  exact U.hv (hx i) (hy i) (by norm_num) (by norm_num) (by norm_num)

theorem jetPair_deriv (x u a d : Phase G) (i : G) :
    HasDerivAt (fun s => jetPair T h (line x a s) (line u d s) i)
      (J T h i a, J T h i d) 0 := by
  have hslot (z w : Phase G) :
      HasDerivAt (fun s => slots (base h) (J T h) (line z w s) i) (J T h i w) 0 := by
    have hl := (hasDerivAt_const (0 : ℝ) z).fun_add ((hasDerivAt_id' (0 : ℝ)).smul_const w)
    rw [one_smul, zero_add] at hl
    exact ((J T h i).hasFDerivAt.comp_hasDerivAt 0 hl).const_add (base h)
  exact (hslot x a).prodMk (hslot u d)

theorem jetPair_norm (x u : Phase G) (i : G) :
    ‖(jetPair T h x u i).1 - (jetPair T h x u i).2‖ = ‖J T h i (x-u)‖ := by
  change ‖(base h + J T h i x) - (base h + J T h i u)‖ = _
  rw [add_sub_add_left_eq_sub, (J T h i).map_sub]

#print axioms jetPair_mid
#print axioms jetPair_step
#print axioms defect_mid_half
#print axioms defect_mid
#print axioms inside_mid
#print axioms jetPair_deriv
#print axioms jetPair_norm

end EMKG.Full.PositiveStep

