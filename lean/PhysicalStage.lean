import PhysicalRealization

/-! A concrete pair of velocities for the tapered Galerkin evolution.
The high and low norms are related by a fixed diagonal map. -/
noncomputable section
namespace EMKG.Uniform.Torus
open Projection MeasureTheory Full Full.CoupledSymbol Series
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192
variable {α ι : Type} [Fintype α] {s : ℕ} {C A : ℝ} {δ : ι → ι → ℝ}
  {j : ι → Spatial → OJet}

open Physical (I q N)
open TimeRef
namespace Family
variable {κ e m L : ℝ} {b : Module.Basis α ℝ State} {n : ℕ}

abbrev SpaceN (α : Type) [Fintype α] (n : ℕ) := Modes (Band n) (Fibre α)

def filtered (s : ℕ) (z : SpaceN α n) (i : Band n) : Fibre α :=
  (wt s (mode n i))⁻¹ • (J (mode n) (taper n) z i)

theorem filtered_sub (s : ℕ) (z y : SpaceN α n) :
    weighted s (mode n) (filtered s z - filtered s y) = J (mode n) (taper n) (z-y) := by
  ext1 i
  change wt s _ • (filtered s z i - filtered s y i) = _
  rw [filtered,filtered,← smul_sub,smul_inv_smul₀ (wt_pos s _).ne',map_sub]
  rfl

def weaken (α : Type) [Fintype α] (n : ℕ) : SpaceN α n →ₗ[ℝ] SpaceN α n :=
  (J (mode n) (fun d => (1+‖d‖)⁻¹)).toLinearMap

theorem weak_rhs (s : ℕ) (B : Coeff (Fibre α)) (u f : Band n → Fibre α) :
    weaken α n (Projection.rhs (s+1) (rotation α) B u f) =
    Projection.rhs s (rotation α) B u f := by
  let W := weaken α n
  have swap (z : SpaceN α n) : W (J (mode n) (taper n) z) = J (mode n) (taper n) (W z) := by
    ext1 i
    exact smul_comm (1+‖mode n i‖)⁻¹ (taper n (mode n i)) (z i)
  have low (z : Band n → Fibre α) :
      W (weighted (s+1) (mode n) z) = weighted s (mode n) z := by
    ext1 i
    change (1+‖mode n i‖)⁻¹ • (wt (s+1) _ • z i) = wt s _ • z i
    rw [wt,pow_succ',mul_smul,inv_smul_smul₀ (by positivity)]
    rfl
  have mult (M : Kernel (Fibre α)) (z : Band n → Fibre α) :
      W (multiply (s+1) (mode n) M z) = multiply s (mode n) M z := by
    have eq (r : ℕ) : multiply r (mode n) M z = weighted r (mode n)
        (fun i => ∑ j, M (mode n i-mode n j) (z j)) := by
      ext1 i
      exact (Finset.smul_sum ..).symm
    rw [eq,eq,low]
  change W _ = _
  simp only [Projection.rhs,swap,map_add,map_sum,low,mult]

variable (p : Family (s+1) δ j κ e m b A)

def form (t : ι) (n : ℕ) : Form (SpaceN α n) :=
  (innerSL ℝ).comp ((Projection.restrict (mode n)).comp
    ((multiplier (op (p.metric t))).comp (extend (mode n))))

def velocity (t : ι) (z : SpaceN α n) : SpaceN α n :=
  Projection.rhs (s+1) (rotation α) (fun a => op (p.field t a)) (filtered (s+1) z)
    (fun i => p.force t (mode n i))

theorem stage (hκ : κ ≠ 0) (hs : 4 ≤ s) (hc : 0 ≤ C) (mom : Moment C)
    (big : limitCost (s+1) C A ≤ L) (hn : 0 < (n:ℝ)) (t w : ι) (z y : SpaceN α n)
    (close : δ t w ≤ ‖z-y‖)
    (rough : Size (s+1) (mode n) (fun i => ‖filtered (s+1) z i‖) L)
    (smooth : Size (s+2) (mode n) (fun i => ‖filtered (s+1) y i‖) L) :
    Uniform.Realizes s n C L (p.form t n) (z-y) (p.velocity t z) (p.velocity w y)
      (weaken α n (p.velocity t z)) := by
  have le : A ≤ L := (le_max_left _ _).trans big
  have diff : A*δ t w ≤ L*‖z-y‖ := (mul_le_mul_of_nonneg_left close p.hA).trans
    (mul_le_mul_of_nonneg_right le (norm_nonneg _))
  exact (p.data hκ mom big t).realizes hs hc mom hn (p.form t n)
    (LinearIsometry.id) (z-y) (p.velocity t z) (p.velocity w y) (weaken α n (p.velocity t z))
    (filtered (s+1) z) (filtered (s+1) y)
    (fun i => p.force t (mode n i)) (fun i => p.force w (mode n i))
    (fun a => op (p.field w a)) (fun _ _ => rfl) (filtered_sub _ z y) rfl rfl
    (congrArg norm (weak_rhs s _ _ _)) rough smooth
    (fun a => ((p.df t w a).mono diff).2 _) (band_size ((p.dr t w).mono diff) n)
    (band_size_lower ((p.hr t).mono le) n)

#print axioms filtered_sub
#print axioms weak_rhs
#print axioms form
#print axioms stage
end Family
end EMKG.Uniform.Torus
