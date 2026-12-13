import UniformFamily
import ContinuumDensity

/-! Spectral estimates for the charged derivative and the entire
matter contribution to the continuum Hamiltonian density. -/
noncomputable section
namespace EMKG.Uniform.Series
open Full Physical Repair.Midpoint Repair.Midpoint.Gauge
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192

variable {ι : Type} {δ : ι → ι → ℝ} {s : ℕ}

def PlaneFamily (s : ℕ) {ι : Type} (δ : ι → ι → ℝ) (φ : ι → Spatial → Plane) : Prop :=
  Controlled s δ (fun t x => (φ t x).1) ∧ Controlled s δ (fun t x => (φ t x).2)

theorem dot_control {φ p : ι → Spatial → Plane} (h : PlaneFamily s δ φ)
    (k : PlaneFamily s δ p) (hs : 4 ≤ s) :
    Controlled s δ (fun t x => dot (φ t x) (p t x)) :=
  (h.1.mul k.1 hs).add (h.2.mul k.2 hs) hs

theorem charged_control {φ d : ι → Spatial → Plane} {a : ι → Spatial → ℝ}
    (e : ℝ) (ha : Controlled s δ a) (h : PlaneFamily s δ φ) (k : PlaneFamily s δ d)
    (hs : 4 ≤ s) : PlaneFamily s δ (fun t x => chargedD e (a t x) (φ t x) (d t x)) := by
  have ea := (Controlled.const e).mul ha hs
  exact ⟨k.1.sub (ea.mul h.2 hs) hs,k.2.add (ea.mul h.1 hs) hs⟩

def matterPart (e μ : ℝ) (j : OJet) :=
  let X := j.1.1
  let φ := j.2.1.1
  let p := j.2.1.2
  let E := j.2.2.1.2
  let B := j.2.2.2.2
  let w := fun i => chargedD e (j.2.2.1.1 i) φ (j.2.2.2.1.2 i)
  N X * (((∑ i, ∑ k, q X i k * E i * E k) + dot p p) / (2 * vol X) +
       vol X / 4 * (∑ i, ∑ j, ∑ k, ∑ l, inv X i k * inv X j l * B i j * B k l) +
       vol X / 2 * ((∑ i, ∑ j, inv X i j * dot (w i) (w j)) + μ ^ 2 * dot φ φ)) +
      ∑ i, shift X i * ((∑ j, E j * B i j) + dot p (w i))

structure MatterFamily (s : ℕ) {ι : Type} (δ : ι → ι → ℝ) (j : ι → Spatial → OJet) : Prop where
  scalar : PlaneFamily s δ (fun t x => (j t x).2.1.1)
  momentum : PlaneFamily s δ (fun t x => (j t x).2.1.2)
  potential : ∀ i, Controlled s δ (fun t x => (j t x).2.2.1.1 i)
  electric : ∀ i, Controlled s δ (fun t x => (j t x).2.2.1.2 i)
  gradient : ∀ i, PlaneFamily s δ (fun t x => (j t x).2.2.2.1.2 i)
  curl : ∀ i l, Controlled s δ (fun t x => (j t x).2.2.2.2 i l)

theorem matter_control {j : ι → Spatial → OJet} (e μ : ℝ) (hs : 4 ≤ s)
    (d : MatterFamily s δ j)
    (hq : ∀ i l, Controlled s δ (fun t x => q (j t x).1.1 i l))
    (hn : Controlled s δ (fun t x => N (j t x).1.1))
    (hw : ∀ i, Controlled s δ (fun t x => shift (j t x).1.1 i))
    (hi : ∀ i l, Controlled s δ (fun t x => inv (j t x).1.1 i l))
    (hv : Controlled s δ (fun t x => vol (j t x).1.1))
    (hr : Controlled s δ (fun t x => (vol (j t x).1.1)⁻¹)) :
    Controlled s δ (fun t x => matterPart e μ (j t x)) := by
  have w (i : I) := charged_control e (d.potential i) d.scalar (d.gradient i) hs
  have el := Controlled.sum (fun i => Controlled.sum (fun k =>
    ((hq i k).mul (d.electric i) hs).mul (d.electric k) hs) hs) hs
  have p := el.add (dot_control d.momentum d.momentum hs) hs
  have mag := Controlled.sum (fun i => Controlled.sum (fun l =>
    Controlled.sum (fun k => Controlled.sum (fun r =>
      ((((hi i k).mul (hi l r) hs).mul (d.curl i l) hs).mul (d.curl k r) hs)) hs) hs) hs) hs
  have grad := Controlled.sum (fun i => Controlled.sum (fun l =>
    (hi i l).mul (dot_control (w i) (w l) hs) hs) hs) hs
  have pot := grad.add ((Controlled.const (μ^2)).mul (dot_control d.scalar d.scalar hs) hs) hs
  have flow := Controlled.sum (fun i => (hw i).mul
    ((Controlled.sum (fun l => (d.electric l).mul (d.curl i l) hs) hs).add
      (dot_control d.momentum (w i) hs) hs) hs) hs
  have rv : Controlled s δ (fun t x => (2 * vol (j t x).1.1)⁻¹) := by
    simp only [mul_inv_rev]
    exact hr.mul (.const (2:ℝ)⁻¹) hs
  have term := ((p.mul rv hs).add ((hv.div_const 4 hs).mul mag hs) hs).add
    ((hv.div_const 2 hs).mul pot hs) hs
  simpa only [matterPart,div_eq_mul_inv] using (hn.mul term hs).add flow hs

#print axioms dot_control
#print axioms charged_control
#print axioms matter_control
end EMKG.Uniform.Series
