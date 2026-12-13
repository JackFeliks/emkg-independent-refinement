import ConstraintBase
import ConstraintContactAlgebra

/-! Initial propagation of the planar constraint jets. The evolution
equations are only imposed in the interior of the time slab. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Planar
open Set ConstraintContact
open scoped ContDiff
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

def Balance (C M n Q d l w u b nx bx : SpaceTime → ℝ) (T : ℝ) : Prop :=
  ∀ t ∈ Ioo 0 T, ∀ x : Spatial,
    let z : SpaceTime := (t,x)
    dt C z = b z * dx C 0 z + 2 * bx z * C z + n z * Q z * dx M 0 z +
      (2 * nx z * Q z + 2 * n z * Q z * d z) * M z + n z * (l z + w z) * C z ∧
    dt M z = b z * dx M 0 z + 2 * bx z * M z + (nx z + n z * (u z + d z)) * C z

variable {C M n Q d l w u b nx bx : SpaceTime → ℝ} {T : ℝ}

private theorem dt0 : dt (0 : SpaceTime → ℝ) = 0 := by
  funext z
  simp [dt]

private theorem dx0 : dx (0 : SpaceTime → ℝ) 0 = 0 := by
  funext z
  simp [dx,spatialD]

private theorem D0 (k : ℕ) : D k (0 : SpaceTime → ℝ) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [D,dt0,ih]

private theorem same {f : SpaceTime → ℝ} {k : ℕ} (h : ContDiff ℝ ∞ f) :
    Linked k False f f := ⟨h,h,fun _ _ _ => rfl,False.elim⟩

private theorem next {f r : SpaceTime → ℝ} {k : ℕ} (hT : 0 < T)
    (hf : ContDiff ℝ ∞ f) (init : ∀ x : Spatial, f (0,x) = 0)
    (H : Linked k False r 0) (eq : ∀ t ∈ Ioo 0 T, ∀ x : Spatial, dt f (t,x) = r (t,x)) :
    Contact (k+1) f 0 := by
  apply Contact.extend _ init
  rw [dt0]
  exact (contact_of_open (smooth_dt hf) H.left hT eq k).trans H.agrees

theorem Balance.flat (h : Balance C M n Q d l w u b nx bx T) (hT : 0 < T)
    (hC : ContDiff ℝ ∞ C) (hM : ContDiff ℝ ∞ M) (hn : ContDiff ℝ ∞ n)
    (hQ : ContDiff ℝ ∞ Q) (hd : ContDiff ℝ ∞ d) (hl : ContDiff ℝ ∞ l)
    (hw : ContDiff ℝ ∞ w) (hu : ContDiff ℝ ∞ u) (hb : ContDiff ℝ ∞ b)
    (hnx : ContDiff ℝ ∞ nx) (hbx : ContDiff ℝ ∞ bx)
    (init : ∀ x : Spatial, C (0,x) = 0 ∧ M (0,x) = 0) :
    ∀ k : ℕ, Flat k C ∧ Flat k M := by
  have K (k : ℕ) : Contact k C 0 ∧ Contact k M 0 := by
    induction k with
    | zero =>
      exact ⟨fun _ hi => (Nat.not_lt_zero _ hi).elim, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
    | succ k ih =>
      have c : Linked k False C 0 := ⟨hC,contDiff_const,ih.1,False.elim⟩
      have m : Linked k False M 0 := ⟨hM,contDiff_const,ih.2,False.elim⟩
      have dc : Linked k False (dx C 0) 0 := by
        have E : Linked k False (dx C 0) (dx 0 0) := c.spatial 0
        rwa [dx0] at E
      have dm : Linked k False (dx M 0) 0 := by
        have E : Linked k False (dx M 0) (dx 0 0) := m.spatial 0
        rwa [dx0] at E
      have two : Linked k False (fun _ => (2 : ℝ)) (fun _ => 2) := Linked.const 2
      have a := two.mul (same hbx)
      have p := ((two.mul (same hnx)).mul (same hQ)).add
        (((two.mul (same hn)).mul (same hQ)).mul (same hd))
      have q := (same (k:=k) hnx).add ((same hn).mul ((same hu).add (same hd)))
      have G := ((((same hb).mul dc).add (a.mul c)).add
        (((same hn).mul (same hQ)).mul dm)).add (p.mul m)
      have J := G.add (((same hn).mul ((same hl).add (same hw))).mul c)
      have L := (((same hb).mul dm).add (a.mul m)).add (q.mul c)
      simp only [Pi.zero_apply,mul_zero,add_zero] at J L
      exact ⟨next hT hC (fun x => (init x).1) J (fun t ht x => (h t ht x).1),
        next hT hM (fun x => (init x).2) L (fun t ht x => (h t ht x).2)⟩
  intro k
  constructor
  · intro j hj x
    rw [(K k).1 j hj x,D0]
    rfl
  · intro j hj x
    rw [(K k).2 j hj x,D0]
    rfl

#print axioms Balance.flat
end EMKG.Full.Geometry.Charged.Jets.Planar
