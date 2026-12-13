import GaussBridge
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
First variation of the signed matter Hamiltonian.  The background is held
fixed.  The state path may move all four canonical fields simultaneously.
The two signed copies are differentiated on the same positive-tail labels.
-/

noncomputable section
namespace Repair.Midpoint.Gauge

variable {ι : Type*}

private theorem firstDeriv {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {f : ℝ → A × B} {u : A × B} {z : ℝ}
    (hf : HasDerivAt f u z) : HasDerivAt (fun t => (f t).1) u.1 z :=
  hf.hasFDerivAt.fst

private theorem secondDeriv {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {f : ℝ → A × B} {u : A × B} {z : ℝ}
    (hf : HasDerivAt f u z) : HasDerivAt (fun t => (f t).2) u.2 z :=
  hf.hasFDerivAt.snd

theorem dotDeriv {f g : ℝ → Plane} {u v : Plane} {z : ℝ}
    (hf : HasDerivAt f u z) (hg : HasDerivAt g v z) :
    HasDerivAt (fun t => dot (f t) (g t)) (dot u (g z) + dot (f z) v) z := by
  apply (((firstDeriv hf).fun_mul (firstDeriv hg)).fun_add
    ((secondDeriv hf).fun_mul (secondDeriv hg))).congr_deriv
  unfold dot
  ring

theorem movingRotation {a : ℝ → ℝ} {f : ℝ → Plane} {r z : ℝ} {u : Plane}
    (ha : HasDerivAt a r z) (hf : HasDerivAt f u z) :
    HasDerivAt (fun t => rotate (a t) (f t))
      (rotate (a z) u + spin r (rotate (a z) (f z))) z := by
  have hx := (ha.cos.fun_mul (firstDeriv hf)).fun_sub (ha.sin.fun_mul (secondDeriv hf))
  have hy := (ha.sin.fun_mul (firstDeriv hf)).fun_add (ha.cos.fun_mul (secondDeriv hf))
  apply (hx.prodMk hy).congr_deriv
  ext <;> simp only [rotate, spin, Prod.fst_add, Prod.snd_add] <;> ring

def covariantVariation (T : Shifts ι) (h e : ℝ) (σ : Bool) (y u : State ι)
    (i : Fin 3) (x : ι) : Plane :=
  let θ := e * step h σ * edge T σ y.1.1 i x
  let δθ := e * step h σ * edge T σ u.1.1 i x
  (step h σ)⁻¹ • (rotate θ (u.1.2 (turn T σ i x)) +
    spin δθ (rotate θ (y.1.2 (turn T σ i x))) - u.1.2 x)

def magneticVariation (T : Shifts ι) (h e : ℝ) (σ : Bool) (a da : Edges ι)
    (i j : Fin 3) (x : ι) : ℝ :=
  let c := e * (step h σ) ^ 2
  Real.cos (c * rawCurl T h σ a i j x) * (c * rawCurl T h σ da i j x) / c

section Paths
variable [Fintype ι] {z : ℝ} {Y : ℝ → State ι} {u : State ι}

theorem edgeDeriv (T : Shifts ι) (σ : Bool) {A : ℝ → Edges ι} {dA : Edges ι}
    (ha : HasDerivAt A dA z) (i : Fin 3) (x : ι) :
    HasDerivAt (fun t => edge T σ (A t) i x) (edge T σ dA i x) z := by
  have hi := hasDerivAt_pi.mp ha i
  cases σ
  · exact hasDerivAt_pi.mp hi ((T i).symm x)
  · exact hasDerivAt_pi.mp hi x

theorem rawCurlDeriv (T : Shifts ι) (h : ℝ) (σ : Bool) {A : ℝ → Edges ι} {dA : Edges ι}
    (ha : HasDerivAt A dA z) (i j : Fin 3) (x : ι) :
    HasDerivAt (fun t => rawCurl T h σ (A t) i j x) (rawCurl T h σ dA i j x) z := by
  have he := edgeDeriv T σ ha
  exact (((he j (turn T σ i x)).fun_sub (he j x)).div_const _).fun_sub
    (((he i (turn T σ j x)).fun_sub (he i x)).div_const _)

theorem magneticDeriv (T : Shifts ι) (h e : ℝ) (σ : Bool) {A : ℝ → Edges ι} {dA : Edges ι}
    (ha : HasDerivAt A dA z) (i j : Fin 3) (x : ι) :
    HasDerivAt (fun t => magnetic T h e σ (A t) i j x)
      (magneticVariation T h e σ (A z) dA i j x) z :=
  ((rawCurlDeriv T h σ ha i j x).const_mul (e * (step h σ) ^ 2)).sin.div_const _

theorem covariantDeriv (T : Shifts ι) (h e : ℝ) (σ : Bool)
    (hy : HasDerivAt Y u z) (i : Fin 3) (x : ι) :
    HasDerivAt (fun t => covariant T h e σ (Y t) i x)
      (covariantVariation T h e σ (Y z) u i x) z := by
  have ha := edgeDeriv T σ (firstDeriv (firstDeriv hy)) i x
  have hp := hasDerivAt_pi.mp (secondDeriv (firstDeriv hy))
  exact ((movingRotation (ha.const_mul (e * step h σ)) (hp (turn T σ i x))).fun_sub
    (hp x)).fun_const_smul _

end Paths

/-- Slotwise product rule. No symmetry of either metric array is required.
The ordered magnetic sum retains the factor one quarter. -/
def orientedVariation (T : Shifts ι) (h e : ℝ) (g : Background ι) (σ : Bool)
    (y u : State ι) (x : ι) : ℝ :=
  let v := g.volume x
  let p := y.2.2 x
  let dp := u.2.2 x
  let φ := y.1.2 x
  let dφ := u.1.2 x
  let E := fun i => edge T σ y.2.1 i x
  let dE := fun i => edge T σ u.2.1 i x
  let w := fun i => covariant T h e σ y i x
  let dw := fun i => covariantVariation T h e σ y u i x
  let B := fun i j => magnetic T h e σ y.1.1 i j x
  let dB := fun i j => magneticVariation T h e σ y.1.1 u.1.1 i j x
  g.lapse x * (
    ((∑ i, ∑ j, (g.q x i j * dE i * E j + g.q x i j * E i * dE j)) +
      (dot dp p + dot p dp)) / (2 * v) +
    v / 4 * (∑ i, ∑ j, ∑ k, ∑ l, (g.inv x i k * g.inv x j l * dB i j * B k l +
        g.inv x i k * g.inv x j l * B i j * dB k l)) +
    v / 2 * ((∑ i, ∑ j, g.inv x i j * (dot (dw i) (w j) + dot (w i) (dw j))) +
      g.mass ^ 2 * (dot dφ φ + dot φ dφ))) +
  (∑ i, g.shift x i * ((∑ j, (dE j * B i j + E j * dB i j)) +
    (dot dp (w i) + dot p (dw i))))

variable [Fintype ι]

theorem orientedDensityDeriv (T : Shifts ι) (h e : ℝ) (g : Background ι) (σ : Bool)
    {Y : ℝ → State ι} {u : State ι} {z : ℝ} (hy : HasDerivAt Y u z) (x : ι) :
    HasDerivAt (fun t => orientedDensity T h e g σ (Y t) x)
      (orientedVariation T h e g σ (Y z) u x) z := by
  have hp := hasDerivAt_pi.mp (secondDeriv (secondDeriv hy)) x
  have hφ := hasDerivAt_pi.mp (secondDeriv (firstDeriv hy)) x
  have hE (i : Fin 3) := edgeDeriv T σ (firstDeriv (secondDeriv hy)) i x
  have hw (i : Fin 3) := covariantDeriv T h e σ hy i x
  have hB (i j : Fin 3) := magneticDeriv T h e σ (firstDeriv (firstDeriv hy)) i j x
  unfold orientedDensity orientedVariation
  dsimp only
  refine HasDerivAt.fun_add (HasDerivAt.const_mul _ ?_) ?_
  · refine HasDerivAt.fun_add (HasDerivAt.fun_add ?_ (HasDerivAt.const_mul _ ?_))
      (HasDerivAt.const_mul _ ?_)
    · refine HasDerivAt.div_const (HasDerivAt.fun_add ?_ (dotDeriv hp hp)) _
      refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
      exact ((hE i).const_mul _).fun_mul (hE j)
    · refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
        HasDerivAt.fun_sum fun k _ => HasDerivAt.fun_sum fun l _ => ?_
      exact ((hB i j).const_mul _).fun_mul (hB k l)
    · refine HasDerivAt.fun_add ?_ ((dotDeriv hφ hφ).const_mul _)
      refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
      exact (dotDeriv (hw i) (hw j)).const_mul _
  · refine HasDerivAt.fun_sum fun i _ => HasDerivAt.const_mul _ ?_
    refine HasDerivAt.fun_add ?_ (dotDeriv hp (hw i))
    exact HasDerivAt.fun_sum fun j _ => (hE j).fun_mul (hB i j)

def matterVariation (T : Shifts ι) (h e : ℝ) (g : Background ι) (y u : State ι) : ℝ :=
  g.weight * ∑ x, (orientedVariation T h e g true y u x +
    orientedVariation T h e g false y u x) / 2

theorem hamiltonianPathDeriv (T : Shifts ι) (h e : ℝ) (g : Background ι)
    {Y : ℝ → State ι} {u : State ι} {z : ℝ} (hy : HasDerivAt Y u z) :
    HasDerivAt (fun t => hamiltonian T h e g (Y t)) (matterVariation T h e g (Y z) u) z := by
  unfold hamiltonian matterVariation
  refine HasDerivAt.const_add _ (HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun x _ => ?_))
  exact ((orientedDensityDeriv T h e g true hy x).fun_add
    (orientedDensityDeriv T h e g false hy x)).div_const 2

/-- Tested Fréchet derivative, including the normalization of the original sum. -/
theorem hamiltonianVariation (T : Shifts ι) (h e : ℝ) (g : Background ι) (y u : State ι) :
    fderiv ℝ (hamiltonian T h e g) y u = matterVariation T h e g y u := by
  have hp : HasDerivAt (fun t : ℝ => y + t • u) u 0 := by
    simpa only [one_smul] using! (((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add y)
  have hz : y = y + (0 : ℝ) • u := by simp
  have hf := (differentiableHamiltonian T h e g y).hasFDerivAt.comp_hasDerivAt_of_eq 0 hp hz
  have hd := hamiltonianPathDeriv T h e g hp
  rw [← hz] at hd
  exact hf.unique hd

end Repair.Midpoint.Gauge

#print axioms Repair.Midpoint.Gauge.hamiltonianVariation
