import UCAverage
import OuterBound

/-! A single derivative is spent on the oriented scatter. The spatial
difference quotient is an integral of a derivative at a translate. -/
noncomputable section
namespace EMKG.Full.Length
open Set PositiveStep
open scoped ContDiff
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
variable {ι : Type}

variable {g : ι → Flux}

theorem uc_back (h : UC 4 g) (i : Axis) :
    UC 3 (fun a => back (g a) i) := by
  let p : SignedPoint × ℝ → SignedPoint := fun z =>
    z.1 + z.2 • ((-z.1.1) • ((0 : ℝ),direction i))
  have hs : ContDiff ℝ ∞ p := by unfold p; fun_prop
  exact (((h.diff (0,direction i)).pre p hs).avg).neg

theorem uc_front (h : UC 4 g) (i : Axis) :
    UC 3 (fun a => front (g a) i) := by
  let p : SignedPoint × ℝ → SignedPoint := fun z =>
    z.1 + z.2 • (z.1.1 • ((0 : ℝ),direction i))
  have hs : ContDiff ℝ ∞ p := by unfold p; fun_prop
  exact ((h.diff (0,direction i)).pre p hs).avg

theorem uc_vertexP (h : UC 4 g) : UC 3 (fun a => vertexP (g a)) := by
  have H := h.mono (by decide : 3 ≤ 4)
  have pair (i : Axis) : UC 3 (fun a x => pullY (g a) i x + pullZ (g a) i x) := by
    have B := (uc_back h i).fst.snd.snd
    have F := (uc_front h i).fst.snd.snd
    exact (((B.fst.eval i).sub (F.fst.eval i)).smul 2⁻¹).add
      (((B.snd.eval i).add (F.snd.eval i)).smul 2⁻¹)
  exact (H.fst.fst.add (UC.sum _ pair)).neg

theorem uc_vertexScalarP (h : UC 4 g) :
    UC 3 (fun a => vertexScalarP (g a)) := by
  have H := h.mono (by decide : 3 ≤ 4)
  have pair (i : Axis) : UC 3 (fun a x =>
      (g a (offset i (-x.1) x)).2.2.2.1.1 i + (back (g a) i x).2.2.2.1.2 i) := by
    have hs : ContDiff ℝ ∞ (fun x : SignedPoint => offset i (-x.1) x) := by
      unfold offset; fun_prop
    exact ((H.pre _ hs).snd.snd.snd.fst.fst.eval i).add
      ((uc_back h i).snd.snd.snd.fst.snd.eval i)
  exact (H.snd.fst.fst.add (UC.sum _ pair)).neg

theorem uc_edgeE (h : UC 4 g) (j : Axis) : UC 3 (fun a => edgeE (g a) j) := by
  have H := h.mono (by decide : 3 ≤ 4)
  have pair (i : Axis) : UC 3 (fun a x =>
      (back (g a) i x).2.2.2.2 i j - (back (g a) i x).2.2.2.2 j i) := by
    have B := (uc_back h i).snd.snd.snd.snd
    exact ((B.eval i).eval j).sub ((B.eval j).eval i)
  exact ((H.snd.snd.fst.fst.eval j).add (UC.sum _ pair)).neg

theorem uc_signedVelocity (h : UC 4 g) : UC 3 (fun a => signedVelocity (g a)) := by
  let z : StagePoint → SignedPoint := fun p => (p.1,p.2.1,p.2.2.2)
  let tail (i : Axis) (p : StagePoint) := offset i ((p.2.2.1-(z p).1)/2) (z p)
  have hz : ContDiff ℝ ∞ z := by unfold z; fun_prop
  have ht (i : Axis) : ContDiff ℝ ∞ (tail i) := by unfold tail z offset; fun_prop
  have H := h.mono (by decide : 3 ≤ 4)
  have HA (i : Axis) := (H.pre _ (ht i)).snd.snd.fst.snd.eval i
  have HE (i : Axis) := (uc_edgeE h i).pre _ (ht i)
  have W := H.pre z hz
  exact (W.fst.snd.fst.pair ((uc_vertexP h).pre z hz)).pair
    (((UC.pi _ HA).pair W.snd.fst.snd).pair ((UC.pi _ HE).pair
      ((uc_vertexScalarP h).pre z hz)))

#print axioms uc_back
#print axioms uc_front
#print axioms uc_vertexP
#print axioms uc_vertexScalarP
#print axioms uc_edgeE
#print axioms uc_signedVelocity
end EMKG.Full.Length
