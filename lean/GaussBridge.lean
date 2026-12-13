import Midpoint
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pi

/-!
From a local gauge orbit to an exact Gauss law for canonical midpoint steps.

The only grid geometry used is that each of the three translations permutes
the finite set of vertices. The metric and driver slots can be fixed at
their midpoint values as parameters of the matter Hamiltonian. This file
does not assume infinitesimal Gauss conservation. It derives it from local
gauge invariance and the canonical derivative pairing. The last section
proves gauge invariance and differentiability for the two signed copies
of the written matter Hamiltonian.
-/

noncomputable section

namespace Repair.Midpoint.Gauge

open Filter Topology

abbrev Edges (ι : Type*) := Fin 3 → ι → ℝ
abbrev State (ι : Type*) := (Edges ι × (ι → Plane)) × (Edges ι × (ι → Plane))
abbrev Shifts (ι : Type*) := Fin 3 → Equiv.Perm ι

variable {ι : Type*}

/-- Read off the electric field, p(x) and φ(x) from ((a,φ),(E,p)). -/
def project (x : ι) : State ι →ₗ[ℝ] Local (Edges ι) where
  toFun y := (y.2.1, y.2.2 x, y.1.2 x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def div (T : Shifts ι) (h : ℝ) (x : ι) : Edges ι →ₗ[ℝ] ℝ :=
  backwardDiv (fun i => (T i).symm) x h

def density (T : Shifts ι) (h e : ℝ) (y : State ι) (x : ι) : ℝ :=
  gauss (div T h x) e (project x y)

def rate (T : Shifts ι) (h e : ℝ) (y f : State ι) (x : ι) : ℝ :=
  gaussRate (div T h x) e (project x y) (project x f)

def rotate (θ : ℝ) (u : Plane) : Plane :=
  (Real.cos θ * u.1 - Real.sin θ * u.2, Real.sin θ * u.1 + Real.cos θ * u.2)

def spin (ω : ℝ) (u : Plane) : Plane := (-(ω * u.2), ω * u.1)

/-- Lifted potential shifts by minus the forward difference of the gauge
parameter. Both real scalar pairs rotate and the electric field is fixed. -/
def orbit (T : Shifts ι) (h e : ℝ) (y : State ι) (χ : ι → ℝ) (t : ℝ) : State ι :=
  ((fun i x => y.1.1 i x + t * ((χ x - χ (T i x)) / h),
    fun x => rotate (t * (e * χ x)) (y.1.2 x)),
   (y.2.1, fun x => rotate (t * (e * χ x)) (y.2.2 x)))

def generator (T : Shifts ι) (h e : ℝ) (y : State ι) (χ : ι → ℝ) : State ι :=
  ((fun i x => (χ x - χ (T i x)) / h, fun x => spin (e * χ x) (y.1.2 x)),
   (0, fun x => spin (e * χ x) (y.2.2 x)))

theorem orbitZero (T : Shifts ι) (h e : ℝ) (y : State ι) (χ : ι → ℝ) :
    orbit T h e y χ 0 = y := by
  simp [orbit, rotate]

theorem rotateDerivative (ω : ℝ) (u : Plane) :
    HasDerivAt (fun t : ℝ => rotate (t * ω) u) (spin ω u) 0 := by
  have ht := (hasDerivAt_id' (0 : ℝ)).mul_const ω
  have ha := (ht.cos.mul_const u.1).fun_sub (ht.sin.mul_const u.2)
  have hb := (ht.sin.mul_const u.1).fun_add (ht.cos.mul_const u.2)
  simpa [rotate, spin] using! ha.prodMk hb

variable [Fintype ι]

theorem orbitDerivative (T : Shifts ι) (h e : ℝ) (y : State ι) (χ : ι → ℝ) :
    HasDerivAt (orbit T h e y χ) (generator T h e y χ) 0 := by
  have ha : HasDerivAt (fun t : ℝ => fun i x =>
      y.1.1 i x + t * ((χ x - χ (T i x)) / h))
      (fun i x => (χ x - χ (T i x)) / h) 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    apply hasDerivAt_pi.mpr
    intro x
    have H := (hasDerivAt_const (0 : ℝ) (y.1.1 i x)).fun_add
      ((hasDerivAt_id' (0 : ℝ)).mul_const ((χ x - χ (T i x)) / h))
    simpa using! H
  have hr (u : ι → Plane) : HasDerivAt
      (fun t : ℝ => fun x => rotate (t * (e * χ x)) (u x))
      (fun x => spin (e * χ x) (u x)) 0 :=
    hasDerivAt_pi.mpr fun x => rotateDerivative _ _
  exact (ha.prodMk (hr y.1.2)).prodMk ((hasDerivAt_const (0 : ℝ) y.2.1).prodMk (hr y.2.2))

def dot (u v : Plane) : ℝ := u.1 * v.1 + u.2 * v.2

/-- Canonical contraction dH[u] = volume times (q̇·δp − ṗ·δq). -/
def pairing (f u : State ι) : ℝ :=
  (∑ i, ∑ x, f.1.1 i x * u.2.1 i x) - (∑ i, ∑ x, f.2.1 i x * u.1.1 i x) +
  ∑ x, (dot (f.1.2 x) (u.2.2 x) - dot (f.2.2 x) (u.1.2 x))

theorem edgeByParts (T : Shifts ι) (h : ℝ) (E : Edges ι) (χ : ι → ℝ) :
    (∑ i, ∑ x, E i x * ((χ x - χ (T i x)) / h)) = ∑ x, χ x * div T h x E := by
  have hone (i : Fin 3) : (∑ x, E i x * ((χ x - χ (T i x)) / h)) =
      ∑ x, χ x * ((E i x - E i ((T i).symm x)) / h) := by
    have ht : (∑ x, E i x * (χ (T i x) / h)) =
        ∑ x, E i ((T i).symm x) * (χ x / h) := by
      simpa using Equiv.sum_comp (T i) (fun x => E i ((T i).symm x) * (χ x / h))
    calc
      _ = (∑ x, E i x * (χ x / h)) - ∑ x, E i x * (χ (T i x) / h) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro x _
        ring
      _ = _ := by
        rw [ht, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro x _
        ring
  simp_rw [hone]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  change _ = χ x * ∑ i, (E i x - E i ((T i).symm x)) / h
  rw [Finset.mul_sum]

/-- At every configuration the canonical pairing with a gauge direction
is the negative of the Gauss rate smeared by that direction. -/
theorem gaugePairing (T : Shifts ι) (h e : ℝ) (y f : State ι) (χ : ι → ℝ) :
    pairing f (generator T h e y χ) = -∑ x, χ x * rate T h e y f x := by
  simp only [pairing, generator, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_sub]
  rw [edgeByParts, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro x _
  simp [rate, project, gaussRate, charge, dot, spin]
  ring

/-- Gravity variables, couplings and any spatial coefficients are parameters
of H. The volume is arbitrary and nonzero, including a mesh mean factor. -/
def CanonicalAt (H : State ι → ℝ) (y f : State ι) : Prop :=
  ∃ (dH : State ι →L[ℝ] ℝ) (volume : ℝ), volume ≠ 0 ∧ HasFDerivAt H dH y ∧
    ∀ u, dH u = volume * pairing f u

/-- Invariance is only needed near t = 0 for each separate gauge parameter. -/
def InvariantAt (T : Shifts ι) (h e : ℝ) (H : State ι → ℝ) (y : State ι) : Prop :=
  ∀ χ, H ∘ orbit T h e y χ =ᶠ[𝓝 0] fun _ => H y

theorem gaugeTangency (T : Shifts ι) (h e : ℝ) (H : State ι → ℝ) (y f : State ι)
    (hc : CanonicalAt H y f) (hi : InvariantAt T h e H y) (x : ι) :
    rate T h e y f x = 0 := by
  classical
  obtain ⟨dH, c, hc0, hd, hp⟩ := hc
  have hsum (χ : ι → ℝ) : (∑ v, χ v * rate T h e y f v) = 0 := by
    have hpath := hd.comp_hasDerivAt_of_eq 0 (orbitDerivative T h e y χ)
      (orbitZero T h e y χ).symm
    have hv := hpath.unique ((hasDerivAt_const (0 : ℝ) (H y)).congr_of_eventuallyEq (hi χ))
    rw [hp, gaugePairing] at hv
    exact neg_eq_zero.mp ((mul_eq_zero.mp hv).resolve_left hc0)
  simpa [ite_mul] using hsum (fun v => if v = x then 1 else 0)

theorem canonicalResidual (T : Shifts ι) (h e k : ℝ) (H : State ι → ℝ)
    (a b f : State ι) (hc : CanonicalAt H (mid b a) f) (hi : InvariantAt T h e H (mid b a)) :
    density T h e b - density T h e a = rate T h e (mid b a) (b - a - k • f) := by
  funext x
  have ht := gaugeTangency T h e H (mid b a) f hc hi x
  simp only [rate, mid, map_smul, map_add] at ht
  simp only [Pi.sub_apply, density, rate, mid, map_smul, map_add, map_sub]
  simpa only [mid, map_smul, map_add, map_sub] using
    gaussResidual (div T h x) e (project x a) (project x b) (project x f) k ht

theorem canonicalConservation (T : Shifts ι) (h e k : ℝ) (H : State ι → ℝ)
    (a b f : State ι) (hc : CanonicalAt H (mid b a) f) (hi : InvariantAt T h e H (mid b a))
    (hstep : b - a = k • f) : density T h e b = density T h e a := by
  apply sub_eq_zero.mp
  rw [canonicalResidual T h e k H a b f hc hi, hstep, sub_self]
  funext x
  simp [rate]

/-- A finite run allows variable step lengths and a different frozen
gravitational background in H at each step. -/
theorem trajectoryConservation (T : Shifts ι) (h e : ℝ) (k : ℕ → ℝ)
    (H : ℕ → State ι → ℝ) (y f : ℕ → State ι) (N : ℕ)
    (hc : ∀ n < N, CanonicalAt (H n) (mid (y (n+1)) (y n)) (f n))
    (hi : ∀ n < N, InvariantAt T h e (H n) (mid (y (n+1)) (y n)))
    (hs : ∀ n < N, y (n+1) - y n = k n • f n) :
    ∀ n ≤ N, density T h e (y n) = density T h e (y 0) := by
  intro n hn
  induction n with
  | zero => rfl
  | succ n ih =>
    have hlt : n < N := hn
    rw [canonicalConservation T h e (k n) (H n) (y n) (y (n+1)) (f n)
      (hc n hlt) (hi n hlt) (hs n hlt)]
    exact ih (le_of_lt hlt)

section Repaired

/-- All gravitational quantities are frozen when varying the matter slots.
The gauge argument works for arbitrary values of these coefficients. -/
structure Background (ι : Type*) where
  q : ι → Fin 3 → Fin 3 → ℝ
  inv : ι → Fin 3 → Fin 3 → ℝ
  volume : ι → ℝ
  lapse : ι → ℝ
  shift : ι → Fin 3 → ℝ
  mass : ℝ
  vacuum : ℝ
  weight : ℝ

def ForwardCommutes (T : Shifts ι) : Prop :=
  ∀ i j x, T i (T j x) = T j (T i x)

def turn (T : Shifts ι) (σ : Bool) (i : Fin 3) : Equiv.Perm ι :=
  if σ then T i else (T i).symm

def step (h : ℝ) (σ : Bool) := if σ then h else -h

/-- Negative copies use the translated canonical coordinate, with the
sign carried by the step length. -/
def edge (T : Shifts ι) (σ : Bool) (a : Edges ι) (i : Fin 3) (x : ι) : ℝ :=
  if σ then a i x else a i ((T i).symm x)

def covariant (T : Shifts ι) (h e : ℝ) (σ : Bool) (y : State ι) (i : Fin 3) (x : ι) :
    Plane :=
  (step h σ)⁻¹ • (rotate (e * step h σ * edge T σ y.1.1 i x)
    (y.1.2 (turn T σ i x)) - y.1.2 x)

def rawCurl (T : Shifts ι) (h : ℝ) (σ : Bool) (a : Edges ι) (i j : Fin 3) (x : ι) : ℝ :=
  (edge T σ a j (turn T σ i x) - edge T σ a j x) / step h σ -
    (edge T σ a i (turn T σ j x) - edge T σ a i x) / step h σ

def magnetic (T : Shifts ι) (h e : ℝ) (σ : Bool) (a : Edges ι)
    (i j : Fin 3) (x : ι) : ℝ :=
  Real.sin (e * (step h σ) ^ 2 * rawCurl T h σ a i j x) / (e * (step h σ) ^ 2)

omit [Fintype ι] in
theorem turnCommutes (T : Shifts ι) (hc : ForwardCommutes T)
    (σ : Bool) (i j : Fin 3) (x : ι) :
    turn T σ i (turn T σ j x) = turn T σ j (turn T σ i x) := by
  cases σ with
  | true => exact hc i j x
  | false =>
    change (T i).symm ((T j).symm x) = (T j).symm ((T i).symm x)
    apply (T i).injective
    apply (T j).injective
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, hc j i]
    simp

theorem rotateAdd (a b : ℝ) (u : Plane) :
    rotate a (rotate b u) = rotate (a + b) u := by
  ext <;> simp [rotate, Real.sin_add, Real.cos_add] <;> ring

theorem rotateDifference (θ c : ℝ) (u v : Plane) :
    rotate θ (c • (u - v)) = c • (rotate θ u - rotate θ v) := by
  ext <;> simp [rotate] <;> ring

theorem rotateDot (θ : ℝ) (u v : Plane) :
    dot (rotate θ u) (rotate θ v) = dot u v := by
  calc
    _ = (Real.sin θ ^ 2 + Real.cos θ ^ 2) * dot u v := by simp only [rotate, dot]; ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, one_mul]

omit [Fintype ι] in
theorem edgeOrbit (T : Shifts ι) (h e : ℝ) (σ : Bool) (y : State ι)
    (χ : ι → ℝ) (t : ℝ) (i : Fin 3) (x : ι) :
    edge T σ (orbit T h e y χ t).1.1 i x =
      edge T σ y.1.1 i x + t * ((χ x - χ (turn T σ i x)) / step h σ) := by
  cases σ with
  | true => rfl
  | false =>
    change y.1.1 i ((T i).symm x) + t * ((χ ((T i).symm x) - χ (T i ((T i).symm x))) / h) =
      y.1.1 i ((T i).symm x) + t * ((χ x - χ ((T i).symm x)) / -h)
    rw [Equiv.apply_symm_apply]
    ring

omit [Fintype ι] in
theorem covariantOrbit (T : Shifts ι) (h e : ℝ) (hh : h ≠ 0) (σ : Bool)
    (y : State ι) (χ : ι → ℝ) (t : ℝ) (i : Fin 3) (x : ι) :
    covariant T h e σ (orbit T h e y χ t) i x =
      rotate (t * (e * χ x)) (covariant T h e σ y i x) := by
  have hn : step h σ ≠ 0 := by cases σ <;> simp [step, hh]
  have ha : e * step h σ * (edge T σ y.1.1 i x +
      t * ((χ x - χ (turn T σ i x)) / step h σ)) + t * (e * χ (turn T σ i x)) =
      t * (e * χ x) + e * step h σ * edge T σ y.1.1 i x := by
    field_simp
    ring
  rw [covariant, covariant, edgeOrbit, rotateDifference, rotateAdd]
  change (step h σ)⁻¹ • (rotate _ (rotate (t * (e * χ (turn T σ i x))) (y.1.2 (turn T σ i x))) -
    rotate (t * (e * χ x)) (y.1.2 x)) = _
  rw [rotateAdd, ha]

omit [Fintype ι] in
theorem curlOrbit (T : Shifts ι) (hc : ForwardCommutes T) (h e : ℝ) (σ : Bool)
    (y : State ι) (χ : ι → ℝ) (t : ℝ) (i j : Fin 3) (x : ι) :
    rawCurl T h σ (orbit T h e y χ t).1.1 i j x = rawCurl T h σ y.1.1 i j x := by
  simp only [rawCurl, edgeOrbit, turnCommutes T hc σ j i x]
  ring

/-- Full oriented matter density, including mixed inverse-metric terms,
compact magnetic readout, mass, and both covariant shift terms. -/
def orientedDensity (T : Shifts ι) (h e : ℝ) (g : Background ι) (σ : Bool)
    (y : State ι) (x : ι) : ℝ :=
  let v := g.volume x
  let p := y.2.2 x
  let φ := y.1.2 x
  let E := fun i => edge T σ y.2.1 i x
  let w := fun i => covariant T h e σ y i x
  let B := fun i j => magnetic T h e σ y.1.1 i j x
  g.lapse x * (
    ((∑ i, ∑ j, g.q x i j * E i * E j) + dot p p) / (2 * v) +
    v / 4 * (∑ i, ∑ j, ∑ k, ∑ l, g.inv x i k * g.inv x j l * B i j * B k l) +
    v / 2 * ((∑ i, ∑ j, g.inv x i j * dot (w i) (w j)) + g.mass ^ 2 * dot φ φ)) +
  (∑ i, g.shift x i * ((∑ j, E j * B i j) + dot p (w i)))

/-- The normalization and pure gravity contribution do not vary under
the matter gauge orbit. -/
def hamiltonian (T : Shifts ι) (h e : ℝ) (g : Background ι) (y : State ι) : ℝ :=
  g.vacuum + g.weight * ∑ x, (orientedDensity T h e g true y x +
    orientedDensity T h e g false y x) / 2

omit [Fintype ι] in
theorem orientedInvariant (T : Shifts ι) (hc : ForwardCommutes T)
    (h e : ℝ) (hh : h ≠ 0) (g : Background ι) (σ : Bool)
    (y : State ι) (χ : ι → ℝ) (t : ℝ) (x : ι) :
    orientedDensity T h e g σ (orbit T h e y χ t) x = orientedDensity T h e g σ y x := by
  simp only [orientedDensity, covariantOrbit T h e hh, magnetic, curlOrbit T hc]
  simp only [orbit, rotateDot]

theorem repairedInvariant (T : Shifts ι) (hc : ForwardCommutes T) (h e : ℝ) (hh : h ≠ 0)
    (g : Background ι) (y : State ι) : InvariantAt T h e (hamiltonian T h e g) y := by
  intro χ
  exact Eventually.of_forall fun t => by
    simp only [Function.comp_apply, hamiltonian, orientedInvariant T hc h e hh]

theorem repairedConservation (T : Shifts ι) (hc : ForwardCommutes T) (h e k : ℝ)
    (hh : h ≠ 0) (g : Background ι) (a b f : State ι)
    (hcan : CanonicalAt (hamiltonian T h e g) (mid b a) f)
    (hs : b - a = k • f) : density T h e b = density T h e a :=
  canonicalConservation T h e k _ a b f hcan (repairedInvariant T hc h e hh g _) hs

set_option maxHeartbeats 900000 in
theorem differentiableOriented (T : Shifts ι) (h e : ℝ) (g : Background ι)
    (σ : Bool) (x : ι) :
    Differentiable ℝ (fun y : State ι => orientedDensity T h e g σ y x) := by
  cases σ <;> simp only [orientedDensity, covariant, edge, magnetic, rawCurl, rotate,
    dot, Bool.false_eq_true, if_false, if_true, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;> fun_prop

theorem differentiableHamiltonian (T : Shifts ι) (h e : ℝ) (g : Background ι) :
    Differentiable ℝ (hamiltonian T h e g) := by
  have hd (x : ι) : Differentiable ℝ (fun y : State ι =>
      (orientedDensity T h e g true y x + orientedDensity T h e g false y x) / 2) := by
    simp only [div_eq_mul_inv]
    exact ((differentiableOriented T h e g true x).add
      (differentiableOriented T h e g false x)).mul_const _
  have hs := Differentiable.fun_sum (u := (Finset.univ : Finset ι)) (fun x _ => hd x)
  exact (differentiable_const g.vacuum).add (hs.const_mul g.weight)

/-- A finite sequence of canonical midpoint steps for the signed matter
Hamiltonian conserves the Gauss array. Neither differentiability, gauge
invariance nor infinitesimal Gauss conservation is an input to this theorem.
The canonical equation is tested on all matter variations, with the
remaining gravitational variables frozen anew at every midpoint. -/
theorem repairedTrajectory (T : Shifts ι) (hc : ForwardCommutes T) (h e c : ℝ)
    (hh : h ≠ 0) (hn : c ≠ 0) (g : ℕ → Background ι) (k : ℕ → ℝ)
    (y f : ℕ → State ι) (N : ℕ)
    (hcan : ∀ n < N, ∀ u, fderiv ℝ (hamiltonian T h e (g n)) (mid (y (n+1)) (y n)) u =
        c * pairing (f n) u)
    (hs : ∀ n < N, y (n+1) - y n = k n • f n) :
    ∀ n ≤ N, density T h e (y n) = density T h e (y 0) := by
  apply trajectoryConservation T h e k (fun n => hamiltonian T h e (g n)) y f N _ _ hs
  · intro n hlt
    exact ⟨_, c, hn, (differentiableHamiltonian T h e (g n) _).hasFDerivAt, hcan n hlt⟩
  · intro n _
    exact repairedInvariant T hc h e hh (g n) _

end Repaired

end Repair.Midpoint.Gauge

#print axioms Repair.Midpoint.Gauge.orbitDerivative
#print axioms Repair.Midpoint.Gauge.edgeByParts
#print axioms Repair.Midpoint.Gauge.gaugePairing
#print axioms Repair.Midpoint.Gauge.gaugeTangency
#print axioms Repair.Midpoint.Gauge.canonicalResidual
#print axioms Repair.Midpoint.Gauge.canonicalConservation
#print axioms Repair.Midpoint.Gauge.trajectoryConservation
#print axioms Repair.Midpoint.Gauge.covariantOrbit
#print axioms Repair.Midpoint.Gauge.curlOrbit
#print axioms Repair.Midpoint.Gauge.repairedInvariant
#print axioms Repair.Midpoint.Gauge.repairedConservation
#print axioms Repair.Midpoint.Gauge.differentiableHamiltonian
#print axioms Repair.Midpoint.Gauge.repairedTrajectory
