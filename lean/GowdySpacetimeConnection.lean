import EMKGPropagation
/-! Coordinate connection for the diagonal areal metric in harmonic time. -/
noncomputable section
namespace EMKG.Full.Geometry.Gowdy.Spacetime
open Subsidiary
open scoped Matrix ContDiff
set_option maxHeartbeats 3200000
abbrev Ix := Subsidiary.Index
abbrev SF := Subsidiary.Field
abbrev Four := Subsidiary.EndField
abbrev tI : Ix := none
abbrev xI : Ix := some 0
abbrev yI : Ix := some 1
abbrev zI : Ix := some 2

theorem index_four {P : Ix → Prop} (ht : P tI) (hx : P xI) (hy : P yI) (hz : P zI) :
    ∀ a, P a := by
  intro a; cases a with
  | none => exact ht
  | some i => fin_cases i <;> assumption

/-- Coordinate first derivative with its regularity witness. -/
structure Partial (i : Ix) (z : SpaceTime) (f : SF) (v : ℝ) : Prop where
  diff : Differentiable ℝ f
  eqn : fderiv ℝ f z (axisVector i) = v

theorem Partial.value {i z f v} (h : Partial i z f v) : Subsidiary.coordD i f z = v :=
  (coordD_fderiv i h.diff z).trans h.eqn

theorem partial_of {i z f} (h : ContDiff ℝ ∞ f) : Partial i z f (Subsidiary.coordD i f z) :=
  ⟨h.differentiable (by simp),(coordD_fderiv i (h.differentiable (by simp)) z).symm⟩

theorem partial_const (i : Ix) (z : SpaceTime) (c : ℝ) : Partial i z (fun _ => c) 0 :=
  ⟨differentiable_const _,by simp⟩

theorem Partial.add {i z f g v w} (h : Partial i z f v) (k : Partial i z g w) :
    Partial i z (fun p => f p + g p) (v+w) := by
  refine ⟨h.diff.add k.diff,?_⟩
  change fderiv ℝ (f+g) z _ = _
  rw [((h.diff z).hasFDerivAt.add (k.diff z).hasFDerivAt).fderiv]
  exact congrArg₂ (·+·) h.eqn k.eqn

theorem Partial.mul {i z f g v w} (h : Partial i z f v) (k : Partial i z g w) :
    Partial i z (fun p => f p*g p) (v*g z+f z*w) := by
  refine ⟨h.diff.mul k.diff,?_⟩
  exact ((coordD_fderiv i (h.diff.mul k.diff) z).symm.trans (coordD_product h.diff k.diff i z)).trans (by rw [h.value,k.value])

theorem Partial.inv {i z f v} (h : Partial i z f v) (hn : ∀ p, f p ≠ 0) :
    Partial i z (fun p => (f p)⁻¹) (-v / (f z)^2) := by
  refine ⟨h.diff.inv hn,?_⟩
  change fderiv ℝ (Inv.inv ∘ f) z _ = _
  rw [((hasDerivAt_inv (hn z)).hasFDerivAt.comp z (h.diff z).hasFDerivAt).fderiv]
  simp [h.eqn,div_eq_mul_inv]

/-- r and m are the positive transverse scale and the longitudinal length;
v and w are the logarithmic time and space derivatives of m. -/
structure Frame where
  r : SF
  m : SF
  v : SF
  w : SF
  sr : ContDiff ℝ ∞ r
  sm : ContDiff ℝ ∞ m
  sv : ContDiff ℝ ∞ v
  sw : ContDiff ℝ ∞ w
  rp : ∀ z, 0 < r z
  mp : ∀ z, 0 < m z
  dr : ∀ i z, Partial i z r (if i=tI then r z else 0)
  dm : ∀ i z, Partial i z m (m z * (if i=tI then v z else if i=xI then w z else 0))

def diagTable {A : Type*} (zero a b c : A) (i j : Ix) : A :=
  if i=j then if i=tI then a else if i=xI then b else c else zero

def metric4 (r m : SF) : Four := fun p i j =>
  diagTable 0 (-((r p*m p)^2)) ((m p)^2) (r p) i j

def inverse4 (r m : SF) : Four := fun p i j =>
  diagTable 0 (-((r p*m p)^2)⁻¹) (((m p)^2)⁻¹) ((r p)⁻¹) i j

theorem inverse_exact (d : Frame) : metric4 d.r d.m * inverse4 d.r d.m = 1 := by
  funext p i j
  change (∑ k : Ix, metric4 d.r d.m p i k * inverse4 d.r d.m p k j) = (1:Matrix Ix Ix ℝ) i j
  revert i j
  apply index_four <;> apply index_four <;>
    simp (config := {decide := true}) [metric4,inverse4,diagTable,
      (d.rp p).ne',(d.mp p).ne']

theorem inverse_symmetric (d : Frame) : trans (inverse4 d.r d.m) = inverse4 d.r d.m := by
  funext z i j
  change diagTable _ _ _ _ j i = diagTable _ _ _ _ i j
  by_cases h : i=j <;> simp [diagTable,h,Ne.symm]

def connTable {A : Type*} (zero tt tx xx yy xtt xtx xxx transverse : A) (a i j : Ix) : A :=
  if a=tI then
    if i=tI ∧ j=tI then tt else if (i=tI ∧ j=xI) ∨ (i=xI ∧ j=tI) then tx
    else if i=xI ∧ j=xI then xx else if i=j ∧ i≠tI ∧ i≠xI then yy else zero
  else if a=xI then
    if i=tI ∧ j=tI then xtt else if (i=tI ∧ j=xI) ∨ (i=xI ∧ j=tI) then xtx
    else if i=xI ∧ j=xI then xxx else zero
  else if (i=tI ∧ j=a) ∨ (i=a ∧ j=tI) then transverse else zero

def connection (d : Frame) (i : Ix) : Four := fun p a j =>
  connTable 0 (1+d.v p) (d.w p) (d.v p/(d.r p)^2) (1/(2*d.r p*(d.m p)^2))
    ((d.r p)^2*d.w p) (d.v p) (d.w p) (1/2) a i j

theorem metric_partial (d : Frame) (k i j : Ix) (p : SpaceTime) :
    md k (metric4 d.r d.m) p i j =
      let dr := if k=tI then d.r p else 0
      let du := if k=tI then d.v p else if k=xI then d.w p else 0
      diagTable 0 (-2*(d.r p*d.m p)*(dr*d.m p+d.r p*d.m p*du)) (2*d.m p^2*du) dr i j := by
  let R := d.dr k p
  let M := d.dm k p
  have B := (partial_const k p (-1)).mul ((R.mul M).mul (R.mul M))
  have C := M.mul M
  by_cases e : i=j
  · subst j
    by_cases t : i=tI
    · simp only [md,metric4,diagTable,if_pos t,ite_true]
      convert B.value using 1 <;> (congr 1; funext; ring)
    · by_cases x : i=xI
      · simp only [md,metric4,diagTable,if_neg t,if_pos x,ite_true]
        convert C.value using 1 <;> (congr 1; funext; ring)
      · simpa [md,metric4,diagTable,t,x] using R.value
  · simpa only [md,metric4,diagTable,if_neg e] using (partial_const k p 0).value

theorem connection_exact (d : Frame) : leviCivita (metric4 d.r d.m) (inverse4 d.r d.m) =
    connection d := by
  funext i p a j
  change (∑ k, inverse4 _ _ p a k * firstChristoffel _ i p k j) = _
  revert a i j
  apply index_four <;> apply index_four <;> apply index_four <;>
    simp (config := {decide := true}) [firstChristoffel,metric_partial,connection,connTable,
      inverse4,diagTable]
  all_goals field_simp [(d.rp p).ne',(d.mp p).ne']

end EMKG.Full.Geometry.Gowdy.Spacetime
