import GridLift
import SmoothResidual
import SmoothReadout

/-! Time, physical mesh width, and a real spatial representative.
The signed differentiation length is a separate argument. -/
noncomputable section
namespace EMKG.Full
open Set Filter Relative
open scoped Real Topology
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 140000

abbrev Spatial := Fin 3 → ℝ
abbrev ProfilePoint := ℝ × ℝ × Spatial

def cube : Set Spatial := Icc 0 (fun _ => 2 * π)
def slabBox (τ a : ℝ) : Set ProfilePoint := Icc 0 τ ×ˢ Icc 0 a ×ˢ cube

theorem box_compact (τ a : ℝ) : IsCompact (slabBox τ a) :=
  isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc (α := Spatial)))

theorem box_convex (τ a : ℝ) : Convex ℝ (slabBox τ a) :=
  (convex_Icc 0 τ).prod ((convex_Icc 0 a).prod (convex_Icc (0 : Spatial) (fun _ => 2 * π)))

theorem location_box (n : ℕ) (x : Grid n) : location n x ∈ cube :=
  ⟨fun i => (location_mem n x i).1,fun i => (location_mem n x i).2⟩

theorem lift_box (n : ℕ) (i : Fin 3) (x : Grid n) : forwardLocation n i x ∈ cube :=
  ⟨fun j => (forward_location_mem n i x j).1,fun j => (forward_location_mem n i x j).2⟩

def sampleAt (n : ℕ) (t : ℝ) (x : Grid n) : ProfilePoint := (t,spacing n,location n x)

theorem sample_speed (n : ℕ) (t : ℝ) (x : Grid n) :
    DifferentiableAt ℝ (fun s => sampleAt n s x) t ∧
    ‖deriv (fun s => sampleAt n s x) t‖ ≤ 1 := by
  have H : HasDerivAt (fun s => sampleAt n s x) ((1 : ℝ),(0 : ℝ × Spatial)) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t (spacing n,location n x))
  rw [H.deriv]
  exact ⟨H.differentiableAt,by simp [Prod.norm_def]⟩

theorem sample_dist (t a b : ℝ) (x y : Spatial) :
    ‖((t,a,x) : ProfilePoint) - (t,b,y)‖ = max |a-b| ‖x-y‖ := by
  simp [Prod.norm_def, Real.norm_eq_abs]

/-- Equality of values at pairs of representatives on the same torus fibre. -/
def PeriodicBox {F : Type} (f : ProfilePoint → F) : Prop :=
  ∀ (t h : ℝ) (x y : Spatial), (∀ j, ∃ k : ℤ, x j = y j + (k : ℝ) * (2 * π)) →
    f (t,h,x) = f (t,h,y)

def signedMean (h : ℝ) (F : ℝ × ProfilePoint → CanonicalPoint) (p : ProfilePoint) : CanonicalPoint :=
  (2:ℝ)⁻¹ • (F (h,p) + F (-h,p))

theorem mean_sub (h : ℝ) (F B : ℝ × ProfilePoint → CanonicalPoint) (p : ProfilePoint)
    (hz : F (0,p) = B (0,p)) :
    signedMean h F p - signedMean h B p = signedError h (fun s => (F-B) (s,p)) := by
  simp only [signedError, signedMean, Pi.sub_apply, hz, sub_self, sub_zero, smul_add, smul_sub]
  abel

theorem sites_sub {G : Type} (u w : G → CanonicalPoint) :
    fromSites u - fromSites w = fromSites (fun x => u x - w x) := rfl

#print axioms box_convex
#print axioms mean_sub
end EMKG.Full
