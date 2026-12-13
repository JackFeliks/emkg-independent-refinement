import HyperDerivative

/-! A positive symmetric form for the extended first-order operator on
all independent slots. Positivity needs no bound on the shift. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Hyper
open Physical Finset Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {κ e μ : ℝ} {X : V}


def energy (X : V) (u v : Fast) := gEnergy X u.1 v.1 + md (rest X u.2) v.2

theorem energy_symm (X : V) (u v : Fast) : energy X u v = energy X v u :=
  congrArg₂ (· + ·) (gEnergy_symm X _ _) (rest_symm X _ _)

theorem energy_add (X : V) (u v w : Fast) :
    energy X u (v+w) = energy X u v + energy X u w := by
  have H (a b c : Matter) : md a (b+c) = md a b + md a c := by
    rw [md_comm,md_add,md_comm b,md_comm c]
  simp only [energy,gEnergy,H,Prod.fst_add,Prod.snd_add,Pi.add_apply,inner_add_right,
    mul_add,sum_add_distrib]
  ring

theorem energy_smul (X : V) (t : ℝ) (u v : Fast) :
    energy X u (t • v) = t * energy X u v := by
  have H (a b : Matter) : md a (t • b) = t * md a b := by rw [md_comm,md_scale,md_comm b]
  simp only [energy,gEnergy,H,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,real_inner_smul_right,
    mul_add,mul_sum]
  simp only [mul_left_comm]

theorem energy_pos (hq : (q X).PosDef) (hn : 0 < N X) (u : Fast) (hu : u ≠ 0) :
    0 < energy X u u := by
  obtain ⟨A,B⟩ := gEnergy_nonneg hq hn u.1
  by_cases h : u.2 = 0
  · have E := A.lt_of_ne (fun e => hu (Prod.ext (B e.symm) h))
    simpa [energy,h,md,dot] using E
  exact add_pos_of_nonneg_of_pos A (rest_pos hq hn _ h)

theorem energy_symbol (X : V) (ξ : Spatial) (u v : Fast) :
    energy X (symbol X ξ u) v = energy X u (symbol X ξ v) :=
  congrArg₂ (· + ·) (gSymbol_symm X ξ u.1 v.1) (mSymbol_symm X ξ u.2 v.2)

def baseDot (u v : Base) := ⟪u.1,v.1⟫ + dot u.2.1 v.2.1 + ∑ i, u.2.2 i * v.2.2 i

private theorem base_nonneg (u : Base) :
    0 ≤ baseDot u u ∧ (baseDot u u = 0 → u = 0) := by
  have P := real_inner_self_nonneg (x:=u.1)
  have Q : 0 ≤ dot u.2.1 u.2.1 := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have R := sum_nonneg (s:=univ) (fun i _ => mul_self_nonneg (u.2.2 i))
  refine ⟨add_nonneg (add_nonneg P Q) R,fun H => ?_⟩
  obtain ⟨L,h⟩ := (add_eq_zero_iff_of_nonneg (add_nonneg P Q) R).mp H
  obtain ⟨a,b⟩ := (add_eq_zero_iff_of_nonneg P Q).mp L
  obtain ⟨c,d⟩ := (add_eq_zero_iff_of_nonneg (mul_self_nonneg _) (mul_self_nonneg _)).mp b
  exact Prod.ext (inner_self_eq_zero.mp a) (Prod.ext
    (Prod.ext (mul_self_eq_zero.mp c) (mul_self_eq_zero.mp d))
    (funext fun i => mul_self_eq_zero.mp
      ((sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (u.2.2 j))).mp h i (mem_univ i))))

def metric (κ : ℝ) (X : V) (u v : State) :=
  baseDot u.1 v.1 + energy X (lift κ X u.2) (lift κ X v.2)

def matrix (κ : ℝ) (X : V) (ξ : Spatial) (u : State) : State :=
  (0,back κ X (symbol X ξ (lift κ X u.2)))

theorem metric_symm (κ : ℝ) (X : V) (u v : State) : metric κ X u v = metric κ X v u := by
  unfold metric
  rw [energy_symm]
  simp only [baseDot,dot_flip,real_inner_comm,mul_comm]

theorem metric_add (κ : ℝ) (X : V) (u v w : State) :
    metric κ X u (v+w) = metric κ X u v + metric κ X u w := by
  simp only [metric,baseDot,Prod.fst_add,Prod.snd_add,Pi.add_apply,lift_add,energy_add,
    inner_add_right,dot,mul_add,sum_add_distrib]
  ring

theorem metric_smul (κ : ℝ) (X : V) (t : ℝ) (u v : State) :
    metric κ X u (t • v) = t * metric κ X u v := by
  simp only [metric,baseDot,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,lift_smul,energy_smul,
    real_inner_smul_right,dot,smul_eq_mul,mul_add,mul_sum]
  simp only [mul_left_comm]

theorem metric_pos (hk : κ ≠ 0) (hq : (q X).PosDef) (hn : 0 < N X)
    (u : State) (hu : u ≠ 0) : 0 < metric κ X u u := by
  obtain ⟨A,B⟩ := base_nonneg u.1
  have L : lift κ X 0 = 0 := by simp [lift,liftG,Repair.JetVariation.reduced]
  by_cases h : u.2 = 0
  · have F := A.lt_of_ne (fun e => hu (Prod.ext (B e.symm) h))
    have Z : energy X 0 0 = 0 := by simp [energy,gEnergy,md,dot]
    simpa only [metric,h,L,Z,add_zero] using F
  exact add_pos_of_nonneg_of_pos A (energy_pos hq hn _ (fun h0 =>
    h ((lift_bijective hk hq hn).1 (h0.trans L.symm))))

theorem metric_matrix (hk : κ ≠ 0) (hq : (q X).PosDef) (hn : 0 < N X)
    (ξ : Spatial) (u v : State) :
    metric κ X (matrix κ X ξ u) v = metric κ X u (matrix κ X ξ v) := by
  have H (w : Fast) : lift κ X (back κ X w) = w := Prod.ext (lift_back hk hq hn w.1) rfl
  simp only [metric,matrix,H,energy_symbol]
  simp [baseDot,dot]

#print axioms metric_matrix
#print axioms metric_pos
end EMKG.Full.Geometry.Charged.Jets.Hyper
