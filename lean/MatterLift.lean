import GaussBridge
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
A fixed-dimensional linear observation of the signed canonical matter
fields. The apparent inverse mesh factors in the nonlinear readouts are
removed analytically. The observation itself still takes first differences.
The smooth extension is defined on independent slots, also at mesh zero.
-/

noncomputable section
namespace EMKG.MatterLift
open Repair.Midpoint Repair.Midpoint.Gauge
open Filter Topology

abbrev Vector := Fin 3 → ℝ
abbrev Tensor := Fin 3 → Fin 3 → ℝ
abbrev Planes := Fin 3 → Plane

/-- ((link, electric), (translated scalar, ordinary scalar difference), raw curl). -/
abbrev Signed := (Vector × Vector) × (Planes × Planes) × Tensor

/-- The vertex pair (φ,p) is shared by the two orientations. -/
abbrev Slots := (Plane × Plane) × Signed × Signed

variable {ι : Type*}

def signed (T : Shifts ι) (h : ℝ) (σ : Bool) (x : ι) (y : State ι) : Signed :=
  ((fun i => edge T σ y.1.1 i x, fun i => edge T σ y.2.1 i x),
   (fun i => y.1.2 (turn T σ i x),
    fun i => (step h σ)⁻¹ • (y.1.2 (turn T σ i x) - y.1.2 x)),
   fun i j => rawCurl T h σ y.1.1 i j x)

private theorem signed_add (T : Shifts ι) (h : ℝ) (σ : Bool) (x : ι) (y u : State ι) :
    signed T h σ x (y + u) = signed T h σ x y + signed T h σ x u := by
  cases σ <;> ext <;> simp [signed, rawCurl, edge] <;> ring

private theorem signed_smul (T : Shifts ι) (h : ℝ) (σ : Bool) (x : ι) (r : ℝ) (y : State ι) :
    signed T h σ x (r • y) = r • signed T h σ x y := by
  cases σ <;> ext <;> simp [signed, rawCurl, edge] <;> ring

def extract (T : Shifts ι) (h : ℝ) (x : ι) : State ι →ₗ[ℝ] Slots where
  toFun y := ((y.1.2 x, y.2.2 x), signed T h true x y, signed T h false x y)
  map_add' y u := by simp only [signed_add]; rfl
  map_smul' r y := by simp only [signed_smul]; rfl

/-- Remainder of the rotation divided by the signed mesh, added to the
ordinary signed difference. The base point of both divided differences is 0. -/
def scalarReadout (e t a : ℝ) (u d : Plane) : Plane :=
  let θ := e * t * a
  let c := dslope Real.cos 0 θ
  let s := dslope Real.sin 0 θ
  (d.1 + (e * a) * (c * u.1 - s * u.2), d.2 + (e * a) * (s * u.1 + c * u.2))

def magneticReadout (e t b : ℝ) : ℝ :=
  b * dslope Real.sin 0 (e * t ^ 2 * b)

private theorem sin_factor (θ : ℝ) : Real.sin θ = θ * dslope Real.sin 0 θ := by
  simpa only [sub_zero, Real.sin_zero, smul_eq_mul] using (sub_smul_dslope Real.sin 0 θ).symm

private theorem cos_factor (θ : ℝ) : Real.cos θ = 1 + θ * dslope Real.cos 0 θ := by
  have hc := sub_smul_dslope Real.cos 0 θ
  simp only [sub_zero, Real.cos_zero, smul_eq_mul] at hc
  rw [hc]
  ring

theorem scalarReadout_eq (e t a : ℝ) (u φ : Plane) (ht : t ≠ 0) :
    scalarReadout e t a u (t⁻¹ • (u - φ)) = t⁻¹ • (rotate (e * t * a) u - φ) := by
  ext <;> simp only [scalarReadout, rotate, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
    Prod.snd_sub, smul_eq_mul, sin_factor (e * t * a), cos_factor (e * t * a)] <;>
    field_simp <;> ring

theorem magneticReadout_eq (e t b : ℝ) (ht : t ≠ 0) (he : e ≠ 0) :
    magneticReadout e t b = Real.sin (e * t ^ 2 * b) / (e * t ^ 2) := by
  rw [sin_factor (e * t ^ 2 * b), magneticReadout]
  field_simp

def orientedEnergy (e μ t : ℝ) (q inv : Tensor) (v N : ℝ) (β : Vector)
    (φ p : Plane) (s : Signed) : ℝ :=
  let E := s.1.2
  let w := fun i => scalarReadout e t (s.1.1 i) (s.2.1.1 i) (s.2.1.2 i)
  let B := fun i j => magneticReadout e t (s.2.2 i j)
  N * (
    ((∑ i, ∑ j, q i j * E i * E j) + dot p p) / (2 * v) +
    v / 4 * (∑ i, ∑ j, ∑ k, ∑ l, inv i k * inv j l * B i j * B k l) +
    v / 2 * ((∑ i, ∑ j, inv i j * dot (w i) (w j)) + μ ^ 2 * dot φ φ)) +
  (∑ i, β i * ((∑ j, E j * B i j) + dot p (w i)))

def localEnergy (e μ h : ℝ) (q inv : Tensor) (v N : ℝ) (β : Vector) (s : Slots) : ℝ :=
  (orientedEnergy e μ h q inv v N β s.1.1 s.1.2 s.2.1 +
   orientedEnergy e μ (-h) q inv v N β s.1.1 s.1.2 s.2.2) / 2

theorem orientedEnergy_eq (T : Shifts ι) (h e : ℝ) (g : Background ι) (σ : Bool)
    (y : State ι) (x : ι) (hh : h ≠ 0) (he : e ≠ 0) :
    orientedEnergy e g.mass (step h σ) (g.q x) (g.inv x) (g.volume x) (g.lapse x)
      (g.shift x) (y.1.2 x) (y.2.2 x) (signed T h σ x y) = orientedDensity T h e g σ y x := by
  have ht : step h σ ≠ 0 := by cases σ <;> simp [step, hh]
  simp only [orientedEnergy, signed, scalarReadout_eq _ _ _ _ _ ht,
    magneticReadout_eq _ _ _ ht he, orientedDensity, covariant, magnetic]

theorem localEnergy_eq (T : Shifts ι) (h e : ℝ) (g : Background ι)
    (y : State ι) (x : ι) (hh : h ≠ 0) (he : e ≠ 0) :
    localEnergy e g.mass h (g.q x) (g.inv x) (g.volume x) (g.lapse x) (g.shift x)
      (extract T h x y) =
      (orientedDensity T h e g true y x + orientedDensity T h e g false y x) / 2 := by
  rw [← orientedEnergy_eq T h e g true y x hh he, ← orientedEnergy_eq T h e g false y x hh he]
  rfl

theorem analytic_divided_difference (f : ℝ → ℝ) (hf : ∀ x, AnalyticAt ℝ f x) (x : ℝ) :
    AnalyticAt ℝ (dslope f 0) x := by
  rcases eq_or_ne x 0 with rfl | hx
  · obtain ⟨p, hp⟩ := hf 0
    exact hp.has_fpower_series_dslope_fslope.analyticAt
  · have hq : AnalyticAt ℝ (fun y => (f y - f 0) / y) x :=
      ((hf x).sub analyticAt_const).div analyticAt_id hx
    apply hq.congr
    filter_upwards [eventually_ne_nhds hx] with y hy
    rw [dslope_of_ne _ hy, slope_def_field, sub_zero]

section Smooth
variable {n : WithTop ENat} {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {z : A}

private theorem smoothDot {p q : A → Plane}
    (hp : ContDiffAt ℝ n p z) (hq : ContDiffAt ℝ n q z) :
    ContDiffAt ℝ n (fun x => dot (p x) (q x)) z :=
  (hp.fst.mul hq.fst).add (hp.snd.mul hq.snd)

private theorem smoothSinSlope {f : A → ℝ} (hf : ContDiffAt ℝ n f z) :
    ContDiffAt ℝ n (fun x => dslope Real.sin 0 (f x)) z :=
  (analytic_divided_difference Real.sin (fun _ => Real.analyticAt_sin) (f z)).contDiffAt.comp z hf

private theorem smoothCosSlope {f : A → ℝ} (hf : ContDiffAt ℝ n f z) :
    ContDiffAt ℝ n (fun x => dslope Real.cos 0 (f x)) z :=
  (analytic_divided_difference Real.cos (fun _ => Real.analyticAt_cos) (f z)).contDiffAt.comp z hf

theorem scalarReadout_contDiffAt (e : ℝ) {t a : A → ℝ} {u d : A → Plane}
    (ht : ContDiffAt ℝ n t z) (ha : ContDiffAt ℝ n a z)
    (hu : ContDiffAt ℝ n u z) (hd : ContDiffAt ℝ n d z) :
    ContDiffAt ℝ n (fun x => scalarReadout e (t x) (a x) (u x) (d x)) z := by
  have he : ContDiffAt ℝ n (fun _ : A => e) z := contDiffAt_const
  have hθ := (he.mul ht).mul ha
  have hc := smoothCosSlope hθ
  have hs := smoothSinSlope hθ
  exact (hd.fst.add ((he.mul ha).mul ((hc.mul hu.fst).sub (hs.mul hu.snd)))).prodMk
    (hd.snd.add ((he.mul ha).mul ((hs.mul hu.fst).add (hc.mul hu.snd))))

theorem magneticReadout_contDiffAt (e : ℝ) {t b : A → ℝ}
    (ht : ContDiffAt ℝ n t z) (hb : ContDiffAt ℝ n b z) :
    ContDiffAt ℝ n (fun x => magneticReadout e (t x) (b x)) z := by
  have he : ContDiffAt ℝ n (fun _ : A => e) z := contDiffAt_const
  exact hb.mul (smoothSinSlope ((he.mul (ht.pow 2)).mul hb))

theorem orientedEnergy_contDiffAt (e μ : ℝ) {t : A → ℝ} {q inv : A → Tensor}
    {v N : A → ℝ} {β : A → Vector} {φ p : A → Plane} {s : A → Signed}
    (ht : ContDiffAt ℝ n t z)
    (hq : ∀ i j, ContDiffAt ℝ n (fun x => q x i j) z)
    (hi : ∀ i j, ContDiffAt ℝ n (fun x => inv x i j) z)
    (hv : ContDiffAt ℝ n v z) (hN : ContDiffAt ℝ n N z)
    (hβ : ∀ i, ContDiffAt ℝ n (fun x => β x i) z)
    (hφ : ContDiffAt ℝ n φ z) (hp : ContDiffAt ℝ n p z)
    (hs : ContDiffAt ℝ n s z) (hpos : 0 < v z) :
    ContDiffAt ℝ n (fun x => orientedEnergy e μ (t x) (q x) (inv x) (v x) (N x)
      (β x) (φ x) (p x) (s x)) z := by
  have hE := contDiffAt_pi.mp hs.fst.snd
  have hw (i : Fin 3) := scalarReadout_contDiffAt e ht (contDiffAt_pi.mp hs.fst.fst i)
    (contDiffAt_pi.mp hs.snd.fst.fst i) (contDiffAt_pi.mp hs.snd.fst.snd i)
  have hB (i j : Fin 3) := magneticReadout_contDiffAt e ht
    (contDiffAt_pi.mp (contDiffAt_pi.mp hs.snd.snd i) j)
  unfold orientedEnergy
  dsimp only
  refine ContDiffAt.add (hN.mul ?_) ?_
  · refine ContDiffAt.add (ContDiffAt.add ?_ ((hv.div_const _).mul ?_)) ((hv.div_const _).mul ?_)
    · refine ContDiffAt.div (ContDiffAt.add ?_ (smoothDot hp hp))
        (contDiffAt_const.mul hv) (mul_ne_zero (by norm_num) hpos.ne')
      exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ((hq i j).mul (hE i)).mul (hE j)
    · exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
        ContDiffAt.sum fun k _ => ContDiffAt.sum fun l _ =>
          (((hi i k).mul (hi j l)).mul (hB i j)).mul (hB k l)
    · refine ContDiffAt.add ?_ (contDiffAt_const.mul (smoothDot hφ hφ))
      exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
        (hi i j).mul (smoothDot (hw i) (hw j))
  · refine ContDiffAt.sum fun i _ => (hβ i).mul (ContDiffAt.add ?_ (smoothDot hp (hw i)))
    exact ContDiffAt.sum fun j _ => (hE j).mul (hB i j)

/-- Joint regularity at any mesh parameter, including zero. The only
denominator left in the independent coordinates is the volume. -/
theorem localEnergy_contDiffAt (e μ : ℝ) {h : A → ℝ} {q inv : A → Tensor}
    {v N : A → ℝ} {β : A → Vector} {s : A → Slots} {z : A}
    (hh : ContDiffAt ℝ n h z)
    (hq : ∀ i j, ContDiffAt ℝ n (fun x => q x i j) z)
    (hi : ∀ i j, ContDiffAt ℝ n (fun x => inv x i j) z)
    (hv : ContDiffAt ℝ n v z) (hN : ContDiffAt ℝ n N z)
    (hβ : ∀ i, ContDiffAt ℝ n (fun x => β x i) z)
    (hs : ContDiffAt ℝ n s z) (hpos : 0 < v z) :
    ContDiffAt ℝ n (fun x => localEnergy e μ (h x) (q x) (inv x) (v x) (N x) (β x) (s x)) z :=
  ((orientedEnergy_contDiffAt e μ hh hq hi hv hN hβ hs.fst.fst hs.fst.snd hs.snd.fst hpos).add
    (orientedEnergy_contDiffAt e μ hh.neg hq hi hv hN hβ hs.fst.fst hs.fst.snd hs.snd.snd hpos)).div_const 2

end Smooth
end EMKG.MatterLift

#print axioms EMKG.MatterLift.localEnergy_eq
#print axioms EMKG.MatterLift.localEnergy_contDiffAt
