import ContinuumBase

/-! One common gradient field carries every partial of the oriented density.
The outer quotients translate only space, even when the field depends on s.
At an edge the physical midpoint is held fixed as s changes. -/
noncomputable section
namespace EMKG.Full
open scoped ContDiff
open Repair.Midpoint.Gauge
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 150000

abbrev Flux := SignedPoint → OJet

def offset (i : Axis) (b : ℝ) (a : SignedPoint) : SignedPoint :=
  (a.1, a.2 + b • direction i)

def back (g : SignedPoint → OJet) (i : Axis) (a : SignedPoint) : OJet :=
  -signedQuotient g (0,direction i) (-a.1,a)

def front (g : SignedPoint → OJet) (i : Axis) (a : SignedPoint) : OJet :=
  signedQuotient g (0,direction i) (a.1,a)

def pullY (g : SignedPoint → OJet) (i : Axis) (a : SignedPoint) :=
  (2:ℝ)⁻¹ • ((back g i a).1.2.2.1 i - (front g i a).1.2.2.1 i)

def pullZ (g : SignedPoint → OJet) (i : Axis) (a : SignedPoint) :=
  (2:ℝ)⁻¹ • ((back g i a).1.2.2.2 i + (front g i a).1.2.2.2 i)

def vertexP (g : SignedPoint → OJet) (a : SignedPoint) :=
  -((g a).1.1 + ∑ i, (pullY g i a + pullZ g i a))

def vertexScalarP (g : SignedPoint → OJet) (a : SignedPoint) :=
  -((g a).2.1.1 + ∑ i, ((g (offset i (-a.1) a)).2.2.2.1.1 i +
    (back g i a).2.2.2.1.2 i))

def edgeE (g : SignedPoint → OJet) (j : Axis) (a : SignedPoint) :=
  -((g a).2.2.1.1 j + ∑ i, ((back g i a).2.2.2.2 i j - (back g i a).2.2.2.2 j i))

def signedAt (g : SignedPoint → OJet) (h : ℝ) (a : SignedPoint) : CanonicalPoint :=
  let tail := fun j => offset j ((h-a.1)/2) a
  (((g a).1.2.1, vertexP g a),
   (fun j => (g (tail j)).2.2.1.2 j, (g a).2.1.2),
   (fun j => edgeE g j (tail j), vertexScalarP g a))

def signedVelocity (g : SignedPoint → OJet) (p : ℝ × ProfilePoint) :=
  signedAt g p.2.2.1 (p.1,p.2.1,p.2.2.2)

theorem back_nonzero {g : SignedPoint → OJet} (hg : ContDiff ℝ ∞ g) (i : Axis) (a : SignedPoint)
    (hs : a.1 ≠ 0) : back g i a = a.1⁻¹ • (g (offset i (-a.1) a) - g a) := by
  rw [back,signedQuotient_ne hg _ _ _ (neg_ne_zero.mpr hs),inv_neg,neg_smul,neg_neg]
  rcases a with ⟨s,z⟩
  simp only [offset, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero]

theorem front_nonzero {g : SignedPoint → OJet} (hg : ContDiff ℝ ∞ g) (i : Axis) (a : SignedPoint)
    (hs : a.1 ≠ 0) : front g i a = a.1⁻¹ • (g (offset i a.1 a) - g a) := by
  rw [front,signedQuotient_ne hg _ _ _ hs]
  rcases a with ⟨s,z⟩
  simp only [offset, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero]

theorem back_smooth {g : SignedPoint → OJet} (hg : ContDiff ℝ ∞ g) (i : Axis) :
    ContDiff ℝ ∞ (back g i) :=
  ((signedQuotient_smooth hg (0,direction i)).comp
    (by fun_prop : ContDiff ℝ ∞ (fun a : SignedPoint => (-a.1,a)))).neg

theorem front_smooth {g : SignedPoint → OJet} (hg : ContDiff ℝ ∞ g) (i : Axis) :
    ContDiff ℝ ∞ (front g i) :=
  (signedQuotient_smooth hg (0,direction i)).comp
    (by fun_prop : ContDiff ℝ ∞ (fun a : SignedPoint => (a.1,a)))

attribute [local fun_prop] back_smooth front_smooth

theorem vertexP_smooth {g : SignedPoint → OJet} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (vertexP g) := by
  unfold vertexP
  apply ContDiff.neg
  apply ContDiff.add hg.fst.fst
  apply ContDiff.sum
  intro i _
  have B := back_smooth hg i
  have F := front_smooth hg i
  have H : ContDiff ℝ ∞ (fun _ : SignedPoint => (2 : ℝ)⁻¹) := contDiff_const
  exact (H.smul ((contDiff_pi.mp B.fst.snd.snd.fst i).sub
    (contDiff_pi.mp F.fst.snd.snd.fst i))).add
      (H.smul ((contDiff_pi.mp B.fst.snd.snd.snd i).add (contDiff_pi.mp F.fst.snd.snd.snd i)))

theorem vertexScalarP_smooth {g : SignedPoint → OJet} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (vertexScalarP g) := by
  unfold vertexScalarP
  apply ContDiff.neg
  apply ContDiff.add hg.snd.fst.fst
  apply ContDiff.sum
  intro i _
  have hs : ContDiff ℝ ∞ (fun a : SignedPoint => offset i (-a.1) a) := by unfold offset; fun_prop
  exact (contDiff_pi.mp (hg.comp hs).snd.snd.snd.fst.fst i).add
    (contDiff_pi.mp (back_smooth hg i).snd.snd.snd.fst.snd i)

theorem edgeE_smooth {g : SignedPoint → OJet} (hg : ContDiff ℝ ∞ g) (j : Axis) :
    ContDiff ℝ ∞ (edgeE g j) := by
  unfold edgeE
  apply ContDiff.neg
  apply ContDiff.add (contDiff_pi.mp hg.snd.snd.fst.fst j)
  apply ContDiff.sum
  intro i _
  have h := (back_smooth hg i).snd.snd.snd.snd
  exact (contDiff_pi.mp (contDiff_pi.mp h i) j).sub (contDiff_pi.mp (contDiff_pi.mp h j) i)

theorem signedVelocity_smooth {g : SignedPoint → OJet} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (signedVelocity g) := by
  have H := vertexP_smooth hg
  have P := vertexScalarP_smooth hg
  have E := edgeE_smooth hg
  unfold signedVelocity signedAt offset
  fun_prop

#print axioms signedVelocity_smooth
end EMKG.Full
