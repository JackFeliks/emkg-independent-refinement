import ConstraintBase

/-! The ADM constraints preserve every finite order of temporal contact.
The same calculations track periodicity through the spatial derivatives. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Physical Repair.Midpoint Repair.Midpoint.Gauge
open scoped ContDiff Matrix
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

namespace ConstraintContact
variable {U W : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {n : ℕ} {p : Prop}

/-- Smooth functions in contact, with periodicity on the first function
whenever the underlying data are periodic. -/
structure Linked (n : ℕ) (p : Prop) (u v : SpaceTime → U) : Prop where
  left : ContDiff ℝ ∞ u
  right : ContDiff ℝ ∞ v
  agrees : Contact n u v
  periodic : p → FieldPeriodic u

namespace Linked
variable {u v : SpaceTime → U} {w t : SpaceTime → W}

theorem mapAt (h : Linked n p u v) (F : U → W)
    (hu : ∀ z, ContDiffAt ℝ ∞ F (u z)) (hv : ∀ z, ContDiffAt ℝ ∞ F (v z)) :
    Linked n p (fun z => F (u z)) (fun z => F (v z)) :=
  ⟨contDiff_iff_contDiffAt.mpr fun z => (hu z).comp z h.left.contDiffAt,
   contDiff_iff_contDiffAt.mpr fun z => (hv z).comp z h.right.contDiffAt,
   h.agrees.comp h.left h.right hu hv,
   fun hp r x y hxy => congrArg F (h.periodic hp r x y hxy)⟩

theorem map (h : Linked n p u v) (F : U → W) (hF : ContDiff ℝ ∞ F) :
    Linked n p (fun z => F (u z)) (fun z => F (v z)) :=
  h.mapAt F (fun _ => hF.contDiffAt) (fun _ => hF.contDiffAt)

theorem pair (h : Linked n p u v) (k : Linked n p w t) :
    Linked n p (fun z => (u z,w z)) (fun z => (v z,t z)) :=
  ⟨h.left.prodMk k.left,h.right.prodMk k.right,
   h.agrees.pair k.agrees h.left h.right k.left k.right,
   fun hp r x y hxy => Prod.ext (h.periodic hp r x y hxy) (k.periodic hp r x y hxy)⟩

theorem spatial [CompleteSpace U] (h : Linked n p u v) (i : Axis) :
    Linked n p (fun z => spatialD u z i) (fun z => spatialD v z i) :=
  ⟨smooth_dx h.left i,smooth_dx h.right i,h.agrees.spatial h.left h.right i,
    fun hp => field_derivative_periodic h.left (h.periodic hp) (direction i)⟩

theorem const (a : ℝ) : Linked n p (fun _ => a) (fun _ => a) :=
  ⟨contDiff_const,contDiff_const,fun _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩

theorem sum {u v : Axis → SpaceTime → ℝ} (h : ∀ i, Linked n p (u i) (v i)) :
    Linked n p (fun z => ∑ i, u i z) (fun z => ∑ i, v i z) := by
  have H : Linked n p (fun z i => u i z) (fun z i => v i z) := by
    have A : ContDiff ℝ ∞ (fun z i => u i z) := contDiff_pi.mpr (fun i => (h i).left)
    have B : ContDiff ℝ ∞ (fun z i => v i z) := contDiff_pi.mpr (fun i => (h i).right)
    exact ⟨A,B,contact_pi A B fun i => (h i).agrees,
      fun hp r x y hxy => funext fun i => (h i).periodic hp r x y hxy⟩
  exact H.map (fun x => ∑ i, x i) (by fun_prop)

variable {a b c d : SpaceTime → ℝ}

theorem add (h : Linked n p a b) (k : Linked n p c d) :
    Linked n p (fun z => a z + c z) (fun z => b z + d z) :=
  (h.pair k).map (fun x => x.1+x.2) (by fun_prop)

theorem sub (h : Linked n p a b) (k : Linked n p c d) :
    Linked n p (fun z => a z - c z) (fun z => b z - d z) :=
  (h.pair k).map (fun x => x.1-x.2) (by fun_prop)

theorem mul (h : Linked n p a b) (k : Linked n p c d) :
    Linked n p (fun z => a z * c z) (fun z => b z * d z) :=
  (h.pair k).map (fun x => x.1*x.2) (by fun_prop)

theorem div (h : Linked n p a b) (k : Linked n p c d) (hc : ∀ z, c z ≠ 0) (hd : ∀ z, d z ≠ 0) :
    Linked n p (fun z => a z / c z) (fun z => b z / d z) :=
  (h.pair k).mapAt (fun x => x.1/x.2)
    (fun z => contDiffAt_fst.div contDiffAt_snd (hc z))
    (fun z => contDiffAt_fst.div contDiffAt_snd (hd z))

theorem div_const (h : Linked n p a b) (r : ℝ) :
    Linked n p (fun z => a z / r) (fun z => b z / r) :=
  h.map (fun x => x / r) (by fun_prop)

theorem sq (h : Linked n p a b) :
    Linked n p (fun z => a z ^ 2) (fun z => b z ^ 2) :=
  h.map (fun x => x ^ 2) (by fun_prop)

theorem planeDot {a b c d : SpaceTime → Plane} (h : Linked n p a b) (k : Linked n p c d) :
    Linked n p (fun z => dot (a z) (c z)) (fun z => dot (b z) (d z)) :=
  (h.pair k).map (fun x => dot x.1 x.2) (by unfold dot; fun_prop)

theorem metric {X Y : SpaceTime → V} (h : Linked n p X Y) (i j : Axis) :
    Linked n p (fun z => q (X z) i j) (fun z => q (Y z) i j) :=
  h.map (fun x => q x i j) (contDiff_iff_contDiffAt.mpr fun _ => cd_q contDiffAt_id i j)

theorem product {A B C D : SpaceTime → Mat}
    (h : ∀ i j, Linked n p (fun z => A z i j) (fun z => B z i j))
    (k : ∀ i j, Linked n p (fun z => C z i j) (fun z => D z i j)) (i j : Axis) :
    Linked n p (fun z => (A z * C z) i j) (fun z => (B z * D z) i j) := by
  simp only [Matrix.mul_apply]
  exact sum fun l => (h i l).mul (k l j)

theorem trace {A B : SpaceTime → Mat}
    (h : ∀ i j, Linked n p (fun z => A z i j) (fun z => B z i j)) :
    Linked n p (fun z => (A z).trace) (fun z => (B z).trace) := by
  simp only [Matrix.trace,Matrix.diag_apply]
  exact sum fun i => h i i

end Linked
end ConstraintContact
end EMKG.Full.Geometry.Charged.Jets
