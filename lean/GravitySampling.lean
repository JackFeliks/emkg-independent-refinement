import ProfileBox
import SignedQuotient

/-! The exact gravitational part of the transfer from a smooth spatially
periodic field. Time is a spectator for the signed spatial quotient. -/
noncomputable section
namespace EMKG.Full
open Physical
open scoped Real ContDiff
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 120000

abbrev SpaceTime := ℝ × Spatial
def direction (i : Fin 3) : SpaceTime := (0, Pi.single i 1)

def FieldPeriodic {F : Type} (f : SpaceTime → F) : Prop :=
  ∀ (t : ℝ) (x y : Spatial), (∀ j, ∃ k : ℤ, x j = y j + (k : ℝ) * (2 * π)) →
    f (t,x) = f (t,y)

private theorem scale_axis (i : Fin 3) (s : ℝ) :
    s • (Pi.single i (1 : ℝ) : Spatial) = Pi.single i s := by
  ext j
  by_cases hj : j = i
  · subst j
    simp
  · simp [Pi.single_eq_of_ne hj]

theorem signed_sites {F : Type} {f : SpaceTime → F} (hp : FieldPeriodic f)
    (n : ℕ) (t : ℝ) (i : Fin 3) (x : Grid n) :
    f ((t,location n x) + spacing n • direction i) = f (t,location n (moves n i x)) ∧
    f ((t,location n x) + (-spacing n) • direction i) =
      f (t,location n ((moves n i).symm x)) := by
  simp only [direction, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, neg_smul, scale_axis, Prod.neg_mk, neg_zero]
  refine ⟨hp _ _ _ (forward_location_periodic n i x),hp _ _ _ ?_⟩
  intro j
  obtain ⟨k,hk⟩ := forward_location_periodic n i ((moves n i).symm x) j
  rw [Equiv.apply_symm_apply,forwardLocation,Pi.add_apply] at hk
  refine ⟨-k,?_⟩
  rw [Pi.add_apply, Pi.neg_apply, Int.cast_neg]
  linarith

def ray (f : SpaceTime → V) (i : Fin 3) (p : ProfilePoint) (b : ℝ) :=
  signedQuotient f (direction i) (b * p.2.1, p.1,p.2.2)

def gravityProfile (X P : SpaceTime → V) (p : ProfilePoint) : GJet :=
  (X (p.1,p.2.2), P (p.1,p.2.2),
    fun i => (2:ℝ)⁻¹ • (ray X i p 1 + ray X i p (-1)),
    fun i => (2:ℝ)⁻¹ • (ray X i p 1 - ray X i p (-1)))

theorem gravityProfile_smooth {X P : SpaceTime → V}
    (hx : ContDiff ℝ ∞ X) (hp : ContDiff ℝ ∞ P) :
    ContDiff ℝ ∞ (gravityProfile X P) := by
  have H (i : Fin 3) (b : ℝ) : ContDiff ℝ ∞ (fun p => ray X i p b) :=
    (signedQuotient_smooth hx (direction i)).comp
      (by fun_prop : ContDiff ℝ ∞ (fun p : ProfilePoint => (b*p.2.1,p.1,p.2.2)))
  have hc : ContDiff ℝ ∞ (fun p : ProfilePoint => (p.1,p.2.2)) := by fun_prop
  have half : ContDiff ℝ ∞ (fun _ : ProfilePoint => (2 : ℝ)⁻¹) := contDiff_const
  exact (hx.comp hc).prodMk ((hp.comp hc).prodMk
    ((contDiff_pi.mpr fun i => half.smul ((H i 1).add (H i (-1)))).prodMk
      (contDiff_pi.mpr fun i => half.smul ((H i 1).sub (H i (-1))))))

theorem gravityProfile_zero (X P : SpaceTime → V) (t : ℝ) (y : Spatial) :
    gravityProfile X P (t,0,y) =
      (X (t,y), P (t,y), fun i => fderiv ℝ X (t,y) (direction i), 0) := by
  simp only [gravityProfile, ray, mul_zero, signedQuotient_zero, sub_self, smul_zero,
    ← two_smul ℝ, inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]
  rfl

theorem gravityProfile_sample {X : SpaceTime → V} (P : SpaceTime → V)
    (hx : ContDiff ℝ ∞ X) (hp : FieldPeriodic X) (n : ℕ) (t : ℝ) (x : Grid n) :
    observeG (moves n) (spacing n) x
      (fun y => X (t,location n y), fun y => P (t,location n y)) =
      gravityProfile X P (sampleAt n t x) := by
  have hn : spacing n ≠ 0 := (Repair.ProductWords.step_pos _).ne'
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_)) <;> funext i <;>
    simp only [observeG, LinearMap.coe_mk, AddHom.coe_mk, gravityProfile, sampleAt, ray,
      one_mul, neg_one_mul, signedQuotient_ne hx _ _ _ hn, signedQuotient_ne hx _ _ _ (neg_ne_zero.mpr hn),
      (signed_sites hp n t i x).1, (signed_sites hp n t i x).2, inv_neg, mul_inv] <;> module

#print axioms gravityProfile_smooth
#print axioms gravityProfile_zero
#print axioms gravityProfile_sample
end EMKG.Full
