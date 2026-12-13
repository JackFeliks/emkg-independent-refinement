import BandProjection
import Taper

/-! A concrete Sobolev realization by weighted coefficients. The
underlying Hilbert norm is fixed, the coefficient map removes w_s. -/
noncomputable section
namespace EMKG.Uniform.Projection
open Finset TimeRef
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 8192

abbrev Band (m : ℕ) := {n : Freq // ‖n‖ ≤ 2*(m:ℝ)}

instance bandFintype (m : ℕ) : Fintype (Band m) := by
  have h : IsCompact {n : Freq | ‖n‖ ≤ 2*(m:ℝ)} := by
    simpa only [Metric.closedBall,dist_zero_right] using
      isCompact_closedBall (0 : Freq) (2*(m:ℝ))
  exact h.finite_of_discrete.fintype

def mode (m : ℕ) : Band m → Freq := Subtype.val

theorem mode_inj (m : ℕ) : Function.Injective (mode m) := Subtype.val_injective

theorem outside {m : ℕ} (hm : 0 < (m:ℝ)) (n : Freq) (h : n ∉ Set.range (mode m)) :
    taper m n = 0 := by
  apply taper_high hm
  by_contra! h'
  exact h ⟨⟨n,h'.le⟩,rfl⟩

def differences (m : ℕ) : Finset Freq :=
  univ.image fun p : Band m × Band m => mode m p.1 - mode m p.2

theorem covers (m : ℕ) (i j : Band m) : mode m i-mode m j ∈ differences m :=
  mem_image.mpr ⟨(i,j),mem_univ _,rfl⟩

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {m : ℕ}

def unweight (s : ℕ) : Ambient H →ₗ[ℝ] Freq → H where
  toFun v n := (wt s n)⁻¹ • v n
  map_add' u v := by ext n; simp [smul_add]
  map_smul' t v := by ext n; simp [smul_comm t]

theorem parseval (s : ℕ) : Parseval s (unweight (H:=H) s) := by
  intro v
  convert iso v using 1
  funext n
  change (wt s n * ‖(wt s n)⁻¹ • v n‖)^2 = ‖v n‖^2
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (wt_pos s n)),← mul_assoc,
    mul_inv_cancel₀ (wt_pos s n).ne',one_mul]

def truncate (m : ℕ) : Ambient H →ₗ[ℝ] Ambient H :=
  ((extend (mode m)).comp ((J (mode m) (taper m)).comp (restrict (mode m)))).toLinearMap

theorem action (s : ℕ) (hm : 0 < (m:ℝ)) (v : Ambient H) (n : Freq) :
    unweight s (truncate m v) n = taper m n • unweight s v n := by
  change (wt s n)⁻¹ • out (extend (mode m) (J (mode m) (taper m) (restrict (mode m) v))) n =
    taper m n • (wt s n)⁻¹ • out v n
  rw [lift_J _ (mode_inj m) _ (outside hm),smul_comm]

def window (s : ℕ) (hm : 0 < (m:ℝ)) : Window (Ambient H) m :=
  (parseval s).window hm (truncate m) (action s hm)

theorem contract (hm : 0 < (m:ℝ)) (v : Ambient H) : ‖truncate m v‖ ≤ ‖v‖ :=
  (parseval 0).taper_contract _ (action 0 hm) v

theorem tail (s : ℕ) (hm : 0 < (m:ℝ)) {v : Ambient H} {b : ℝ} (hb : 0 ≤ b)
    (high : SpectralCap (s+1) (unweight s v) b) :
    (window s hm).Moment b v ∧ ‖truncate m v - v‖ ≤ b*(m:ℝ)⁻¹ := by
  have mom := (parseval s).taper_moment hm (truncate m) (action s hm) high
  exact ⟨mom,(window s hm).error hm hb mom⟩

#print axioms bandFintype
#print axioms covers
#print axioms parseval
#print axioms action
#print axioms contract
#print axioms tail
end EMKG.Uniform.Projection
