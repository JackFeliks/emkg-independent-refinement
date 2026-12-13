import ContinuumBase

/-! Cotangent coordinates for one orientation of the local Hamiltonian.
The pairing is a sum over all coordinates, including each ordered curl
entry. The ambient product norm need not be an inner product norm. -/
noncomputable section
namespace EMKG.Full
open Physical Finset Repair.Midpoint Repair.Midpoint.Gauge
open scoped RealInnerProductSpace ContDiff
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 110000

theorem odot_add_left (a b u : OJet) : odot (a+b) u = odot a u + odot b u := by
  simp only [odot, dot, Prod.fst_add, Prod.snd_add, Pi.add_apply, inner_add_left,
    add_mul, sum_add_distrib]
  ring

theorem odot_smul_left (r : ℝ) (a u : OJet) : odot (r • a) u = r * odot a u := by
  simp only [odot, dot, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, real_inner_smul_left,
    smul_eq_mul, mul_assoc, ← mul_add, ← mul_sum]

theorem odot_comm (a b : OJet) : odot a b = odot b a := by
  simp only [odot, dot, real_inner_comm, mul_comm]

private def odotLinear : OJet →ₗ[ℝ] Module.Dual ℝ OJet where
  toFun a := {
    toFun := odot a
    map_add' := by
      intro b c
      rw [odot_comm, odot_add_left, odot_comm b, odot_comm c]
    map_smul' := by
      intro r b
      rw [odot_comm, odot_smul_left, odot_comm b, RingHom.id_apply, smul_eq_mul] }
  map_add' := by
    intro a b
    exact LinearMap.ext (fun u => odot_add_left a b u)
  map_smul' := by
    intro r a
    exact LinearMap.ext (fun u => odot_smul_left r a u)

private structure PositiveSquare (A : Type) [Zero A] where
  val : A → ℝ
  nonneg : ∀ a, 0 ≤ val a
  zero : ∀ a, val a = 0 → a = 0

private def PositiveSquare.prod {A B : Type} [Zero A] [Zero B]
    (p : PositiveSquare A) (q : PositiveSquare B) : PositiveSquare (A × B) where
  val x := p.val x.1 + q.val x.2
  nonneg x := add_nonneg (p.nonneg x.1) (q.nonneg x.2)
  zero x hx := by
    have h := (add_eq_zero_iff_of_nonneg (p.nonneg x.1) (q.nonneg x.2)).mp hx
    exact Prod.ext (p.zero x.1 h.1) (q.zero x.2 h.2)

private def PositiveSquare.axes {A : Type} [Zero A] (p : PositiveSquare A) :
    PositiveSquare (Axis → A) where
  val x := ∑ i, p.val (x i)
  nonneg x := sum_nonneg fun i _ => p.nonneg (x i)
  zero x hx := by
    funext i
    exact p.zero _ ((sum_eq_zero_iff_of_nonneg (fun j _ => p.nonneg (x j))).mp hx i (mem_univ i))

private def scalarSquare : PositiveSquare ℝ :=
  ⟨fun a => a * a, mul_self_nonneg, fun _ h => mul_self_eq_zero.mp h⟩

private def vectorSquare : PositiveSquare V :=
  ⟨fun a => ⟪a,a⟫, fun _ => real_inner_self_nonneg, fun _ h => inner_self_eq_zero.mp h⟩

private def observedSquare : PositiveSquare OJet :=
  let v := vectorSquare
  let r := scalarSquare
  let p := r.prod r
  (v.prod (v.prod (v.axes.prod v.axes))).prod
    ((p.prod p).prod ((r.axes.prod r.axes).prod ((p.axes.prod p.axes).prod r.axes.axes)))

private theorem odot_zero (a : OJet) (h : odot a a = 0) : a = 0 := by
  apply observedSquare.zero
  rw [← h]
  simp only [observedSquare, PositiveSquare.prod, PositiveSquare.axes, scalarSquare,
    vectorSquare, odot, dot]
  ring

private theorem odot_bijective : Function.Bijective odotLinear := by
  have hi : Function.Injective odotLinear := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro a ha
    exact odot_zero a (congrArg (fun l : Module.Dual ℝ OJet => l a) ha)
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := ℝ) (V := OJet)).symm).mp hi⟩

private def odotEquiv : OJet ≃ₗ[ℝ] Module.Dual ℝ OJet :=
  LinearEquiv.ofBijective odotLinear odot_bijective

private def raiseDual {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] (d : A ≃ₗ[ℝ] Module.Dual ℝ A) :
    (A →L[ℝ] ℝ) →L[ℝ] A :=
  LinearMap.toContinuousLinearMap {
    toFun := fun p => d.symm p.toLinearMap
    map_add' := fun p q => d.symm.map_add p.toLinearMap q.toLinearMap
    map_smul' := fun r p => d.symm.map_smul r p.toLinearMap
  }

private def representL : (OJet →L[ℝ] ℝ) →L[ℝ] OJet := raiseDual odotEquiv

/-- Coordinates of a covector in the local pairing. -/
def represent (l : OJet →L[ℝ] ℝ) : OJet := representL l

theorem represent_pair (l : OJet →L[ℝ] ℝ) (u : OJet) : odot (represent l) u = l u :=
  congrArg (fun a : Module.Dual ℝ OJet => a u) (odotEquiv.apply_symm_apply l.toLinearMap)

theorem odot_ext {a b : OJet} (h : ∀ u, odot a u = odot b u) : a = b :=
  odotEquiv.injective (LinearMap.ext h)

theorem represent_smooth : ContDiff ℝ ∞ represent := representL.contDiff

/-- All partial derivatives in the oriented jet, at fixed signed spacing. -/
def oGrad (κ e μ s : ℝ) (j : OJet) : OJet :=
  represent (fderiv ℝ (oDensity κ e μ s) j)

theorem oGrad_pair (κ e μ s : ℝ) (j u : OJet) :
    odot (oGrad κ e μ s j) u = fderiv ℝ (oDensity κ e μ s) j u :=
  represent_pair _ _

private theorem oDensity_comp {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (κ e μ : ℝ) (s : A → ℝ) (j : A → OJet) (p : A)
    (hs : ContDiffAt ℝ ∞ s p) (hj : ContDiffAt ℝ ∞ j p)
    (hd : 0 < (q (j p).1.1).det) (hn : 0 < N (j p).1.1) :
    ContDiffAt ℝ ∞ (fun z => oDensity κ e μ (s z) (j z)) p := by
  have a := hj.fst.fst
  exact (gravity_contDiffAt κ a hj.fst.snd.fst hj.fst.snd.snd.fst hj.fst.snd.snd.snd hd hn).add
    (MatterLift.orientedEnergy_contDiffAt e μ (q := fun z => q (j z).1.1)
      (inv := fun z => inv (j z).1.1) (β := fun z => shift (j z).1.1)
      hs (cd_q a) (cd_inv a hd) (cd_vol a hd) (cd_N a) (cd_shift a)
      hj.snd.fst.fst hj.snd.fst.snd hj.snd.snd (Real.sqrt_pos.mpr hd))

theorem oDensity_smooth (κ e μ s : ℝ) (j : OJet)
    (hd : 0 < (q j.1.1).det) (hn : 0 < N j.1.1) :
    ContDiffAt ℝ ∞ (oDensity κ e μ s) j :=
  oDensity_comp κ e μ (fun _ => s) id j contDiffAt_const contDiffAt_id hd hn

private theorem smooth_partial {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (f : ℝ → A → ℝ) (p : ℝ × A) (hf : ContDiffAt ℝ ∞ (Function.uncurry f) p) :
    ContDiffAt ℝ ∞ (fun z : ℝ × A => fderiv ℝ (f z.1) z.2) p := by
  have hj : ContDiffAt ℝ ∞
      (Function.uncurry (fun z : ℝ × A => f z.1)) (p, p.2) :=
    ContDiffAt.comp (g := Function.uncurry f) (f := fun z : (ℝ × A) × A => (z.1.1,z.2))
      (p,p.2) hf (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact ContDiffAt.fderiv (g := Prod.snd) hj contDiffAt_snd (by simp)

/-- Joint smoothness in the spacing and the local fields, including spacing zero. -/
theorem oGrad_smooth (κ e μ : ℝ) (p : ℝ × OJet)
    (hd : 0 < (q p.2.1.1).det) (hn : 0 < N p.2.1.1) :
    ContDiffAt ℝ ∞ (fun z : ℝ × OJet => oGrad κ e μ z.1 z.2) p := by
  have hj : ContDiffAt ℝ ∞ (Function.uncurry (oDensity κ e μ)) p :=
    oDensity_comp κ e μ Prod.fst Prod.snd p contDiffAt_fst contDiffAt_snd hd hn
  exact represent_smooth.contDiffAt.comp p (smooth_partial _ p hj)

#print axioms represent_pair
#print axioms odot_ext
#print axioms oDensity_smooth
#print axioms oGrad_pair
#print axioms oGrad_smooth
end EMKG.Full
