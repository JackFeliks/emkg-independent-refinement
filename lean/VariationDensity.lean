import VariationRules
/-! Lift FamilyMatter to the same algebra. The inverse metric is rebuilt
via cofactors, so its derivatives require no new analytic input. -/
noncomputable section
namespace EMKG.Uniform.Variation
open Full Physical Relative Full.MatterSymbol Series Repair.Midpoint Repair.Midpoint.Gauge
open scoped ContDiff Topology
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192
variable {ι : Type} {δ : ι → ι → ℝ} {s : ℕ} {j : ι → Spatial → OJet}

variable {J : ι → Spatial → OJet}
def PlaneGen (s : ℕ) {ι : Type} (δ : ι → ι → ℝ) (J : ι → Spatial → OJet) (φ : OJet → Plane) : Prop :=
  Gen s δ J (fun x => (φ x).1) ∧ Gen s δ J (fun x => (φ x).2)

theorem dot_control {φ p : OJet → Plane} (h : PlaneGen s δ J φ)
    (k : PlaneGen s δ J p) (hs : 4 ≤ s) :
    Gen s δ J (fun x => dot (φ x) (p x)) :=
  (h.1.mul k.1 hs).add (h.2.mul k.2 hs) hs

theorem charged_control {φ d : OJet → Plane} {a : OJet → ℝ}
    (e : ℝ) (ha : Gen s δ J a) (h : PlaneGen s δ J φ) (k : PlaneGen s δ J d)
    (hs : 4 ≤ s) : PlaneGen s δ J (fun x => chargedD e (a x) (φ x) (d x)) := by
  have ea := (Gen.const e).mul ha hs
  exact ⟨k.1.sub (ea.mul h.2 hs) hs,k.2.add (ea.mul h.1 hs) hs⟩

structure MatterGen (s : ℕ) {ι : Type} (δ : ι → ι → ℝ) (J : ι → Spatial → OJet) (j : OJet → OJet) : Prop where
  scalar : PlaneGen s δ J (fun x => (j x).2.1.1)
  momentum : PlaneGen s δ J (fun x => (j x).2.1.2)
  potential : ∀ i, Gen s δ J (fun x => (j x).2.2.1.1 i)
  electric : ∀ i, Gen s δ J (fun x => (j x).2.2.1.2 i)
  gradient : ∀ i, PlaneGen s δ J (fun x => (j x).2.2.2.1.2 i)
  curl : ∀ i l, Gen s δ J (fun x => (j x).2.2.2.2 i l)

theorem matter_control {j : OJet → OJet} (e μ : ℝ) (hs : 4 ≤ s)
    (d : MatterGen s δ J j)
    (hq : ∀ i l, Gen s δ J (fun x => q (j x).1.1 i l))
    (hn : Gen s δ J (fun x => N (j x).1.1))
    (hw : ∀ i, Gen s δ J (fun x => shift (j x).1.1 i))
    (hi : ∀ i l, Gen s δ J (fun x => inv (j x).1.1 i l))
    (hv : Gen s δ J (fun x => vol (j x).1.1))
    (hr : Gen s δ J (fun x => (vol (j x).1.1)⁻¹)) :
    Gen s δ J (fun x => matterPart e μ (j x)) := by
  have w (i : I) := charged_control e (d.potential i) d.scalar (d.gradient i) hs
  have el := Gen.sum (fun i => Gen.sum (fun k =>
    ((hq i k).mul (d.electric i) hs).mul (d.electric k) hs) hs) hs
  have p := el.add (dot_control d.momentum d.momentum hs) hs
  have mag := Gen.sum (fun i => Gen.sum (fun l =>
    Gen.sum (fun k => Gen.sum (fun r =>
      ((((hi i k).mul (hi l r) hs).mul (d.curl i l) hs).mul (d.curl k r) hs)) hs) hs) hs) hs
  have grad := Gen.sum (fun i => Gen.sum (fun l =>
    (hi i l).mul (dot_control (w i) (w l) hs) hs) hs) hs
  have pot := grad.add ((Gen.const (μ^2)).mul (dot_control d.scalar d.scalar hs) hs) hs
  have flow := Gen.sum (fun i => (hw i).mul
    ((Gen.sum (fun l => (d.electric l).mul (d.curl i l) hs) hs).add
      (dot_control d.momentum (w i) hs) hs) hs) hs
  have rv : Gen s δ J (fun x => (2 * vol (j x).1.1)⁻¹) := by
    simp only [mul_inv_rev]
    exact hr.mul (.const (2:ℝ)⁻¹) hs
  have term := ((p.mul rv hs).add ((hv.div_const 4 hs).mul mag hs) hs).add
    ((hv.div_const 2 hs).mul pot hs) hs
  simpa only [matterPart,div_eq_mul_inv] using (hn.mul term hs).add flow hs



theorem determinant {M : OJet → Mat} (h : ∀ i k, Gen s δ j (fun x => M x i k))
    (hs : 4 ≤ s) : Gen s δ j (fun x => (M x).det) := by
  simp only [Matrix.det_fin_three]
  repeat' first | exact h _ _ | refine Gen.sub ?_ ?_ hs | refine Gen.plus ?_ ?_ | refine Gen.prod ?_ ?_

theorem generate (κ e μ : ℝ) (hs : 4 ≤ s) (a : JetFamily s δ j)
    (b : MetricFamily s δ j) : Gen s δ j (continuumDensity κ e μ) := by
  let X := fun x : OJet => x.1.1
  let P := fun x : OJet => x.1.2.1
  let Y := fun x : OJet => x.1.2.2.1
  have hx (i) : Gen s δ j (fun x => X x i) := .slot (a.config i) (by intros; rfl)
  have hp (i) : Gen s δ j (fun x => P x i) := .slot (a.momentum i) (by intros; rfl)
  have hy (i k) : Gen s δ j (fun x => Y x i k) := .slot (a.gradient i k) (by intros; rfl)
  have hq := q_control hx hs
  have hdet := determinant (M:=fun x => q (X x)) hq hs
  have hv : Gen s δ j (fun x => vol (X x)) := hdet.root (fun _ h => h.1) b.2.1 b.2.2
  have hr := hv.recip (fun _ h => (Real.sqrt_pos.mpr h.1).ne') b.2.2
  have hdi : Gen s δ j (fun x => (q (X x)).det⁻¹) := by
    apply (hr.pow 2 hs).agree
    intro x h
    change (Real.sqrt (q x.1.1).det)⁻¹ ^ 2 = (q x.1.1).det⁻¹
    rw [inv_pow,Real.sq_sqrt h.1.le]
  have hi (i k : I) : Gen s δ j (fun x => inv (X x) i k) := by
    simp only [inv, Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
      Matrix.adjugate_apply]
    refine hdi.prod (determinant ?_ hs)
    intro l m
    by_cases hl : l = k
    · simp only [hl, Matrix.updateRow_self]
      exact .const _
    · simp only [Matrix.updateRow_ne hl]
      exact hq _ _
  have d : MatterGen s δ j (fun x => x) :=
    ⟨⟨.slot a.matter.scalar.1 (by intros; rfl),.slot a.matter.scalar.2 (by intros; rfl)⟩,
      ⟨.slot a.matter.momentum.1 (by intros; rfl),.slot a.matter.momentum.2 (by intros; rfl)⟩,
      fun i => .slot (a.matter.potential i) (by intros; rfl),
      fun i => .slot (a.matter.electric i) (by intros; rfl),
      fun i => ⟨.slot (a.matter.gradient i).1 (by intros; rfl),
        .slot (a.matter.gradient i).2 (by intros; rfl)⟩,
      fun i k => .slot (a.matter.curl i k) (by intros; rfl)⟩
  exact (gravity_control κ hs hx hp hy hi hv hr).plus
    (matter_control e μ hs d hq (N_control hx) (shift_control hx) hi hv hr)

#print axioms matter_control
#print axioms determinant
#print axioms generate
end EMKG.Uniform.Variation
