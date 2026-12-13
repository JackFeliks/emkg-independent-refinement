import TorusBase

/-! A periodic grid selector and its unwrapped lift. The floor is taken on
the universal cover before reduction, including negative coordinates. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Torus
open Set Filter
open scoped ContDiff Topology Real
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 24576
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def pick (n : ℕ) (x : Spatial) : Grid n := fun i => (⌊x i / spacing n⌋ : ℤ)
def floorLift (n : ℕ) (x : Spatial) : Spatial :=
  fun i => spacing n * (⌊x i / spacing n⌋ : ℝ)

theorem pick_periodic (n : ℕ) : FieldPeriodic (fun z => pick n z.2) := by
  intro t x y h
  funext i
  obtain ⟨k,hk⟩ := h i
  have K : x i / spacing n = y i / spacing n + ((k * (↑(n+1 : ℕ)) : ℤ) : ℝ) := by
    rw [hk,← spacing_period n,add_div,Int.cast_mul,Int.cast_natCast]
    have hn := (spacing_pos n).ne'
    field_simp
  change (⌊x i / spacing n⌋ : ZMod (n+1)) = (⌊y i / spacing n⌋ : ZMod (n+1))
  rw [K,Int.floor_add_intCast,Int.cast_add,Int.cast_mul,Int.cast_natCast,
    ZMod.natCast_self,mul_zero,add_zero]

theorem floorLift_error (n : ℕ) (x : Spatial) (i : Axis) :
    0 ≤ x i - floorLift n x i ∧ x i - floorLift n x i < spacing n := by
  have h := spacing_pos n
  have A := (le_div_iff₀ h).mp (Int.floor_le (x i / spacing n))
  have B := (div_lt_iff₀ h).mp (Int.lt_floor_add_one (x i / spacing n))
  unfold floorLift
  constructor <;> linarith

theorem floorLift_delta (n : ℕ) (x y : Spatial) (i : Axis) :
    |(floorLift n y i - floorLift n x i) - (y i - x i)| ≤ spacing n := by
  obtain ⟨a,b⟩ := floorLift_error n x i
  obtain ⟨c,d⟩ := floorLift_error n y i
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem floorLift_close (n : ℕ) (x : Spatial) : ‖floorLift n x - x‖ ≤ spacing n := by
  refine (pi_norm_le_iff_of_nonneg (spacing_pos n).le).mpr fun i => ?_
  rw [Pi.sub_apply,Real.norm_eq_abs,abs_sub_comm,abs_of_nonneg (floorLift_error n x i).1]
  exact (floorLift_error n x i).2.le

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem sample_floor {d : Spatial → E} (hp : FieldPeriodic (fun z => d z.2))
    (n : ℕ) (x : Spatial) : sample n d (pick n x) = d (floorLift n x) := by
  refine (hp 0 (floorLift n x) (location n (pick n x)) ?_).symm
  intro i
  let m := ⌊x i / spacing n⌋
  let a := (pick n x i).val
  have A : ((a : ℤ) : ZMod (n+1)) = (m : ZMod (n+1)) := by
    rw [Int.cast_natCast]
    exact ZMod.natCast_zmod_val (pick n x i)
  obtain ⟨k,hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp A
  have K : (m : ℝ) - a = ((n+1 : ℕ) : ℝ) * (k : ℝ) := by exact_mod_cast hk
  refine ⟨k,?_⟩
  change spacing n * (m : ℝ) = spacing n * a + (k : ℝ) * (2 * π)
  rw [← spacing_period n]
  linear_combination spacing n * K

theorem sample_pick {d : Spatial → E} (hd : ContDiff ℝ ∞ d)
    (hp : FieldPeriodic (fun z => d z.2)) (x : Spatial) :
    Tendsto (fun n => sample n d (pick n x)) atTop (𝓝 (d x)) := by
  simp only [sample_floor hp]
  have H : Tendsto (fun n => floorLift n x) atTop (𝓝 x) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds spacing_limit
      (fun _ => norm_nonneg _) (fun n => floorLift_close n x)
  exact (hd.continuous.tendsto x).comp H

#print axioms pick_periodic
#print axioms sample_pick
end EMKG.Full.Geometry.Charged.Jets.Torus
