import Coercive

/-! Local representation of the coupled comparison functional. The metric
coefficient is evaluated at the first state. The local summand need not
be positive on arbitrary pairs of independent observations. -/
noncomputable section
namespace EMKG.Full.PositiveStep
open EMKG.Relative
open Repair.Midpoint.Gauge (Shifts)
open Finset
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 24576

private def speedEntry (i j : Fin 3) (z : Jet) :=
  Physical.N z.2.1.1 ^ 2 * Physical.inv z.2.1.1 i j

private def wEntry (κ : ℝ) (k : Fin 10) (z : Jet) := reducedJet κ z k
private def yEntry (i : Fin 3) (k : Fin 10) (z : Jet) := z.2.1.2.2.1 i k
private def zEntry (i : Fin 3) (k : Fin 10) (z : Jet) := z.2.1.2.2.2 i k
private def xEntry (k : Fin 10) (z : Jet) := z.2.1.1 k
private def aEntry (i : Fin 3) (z : Jet) := z.2.2.2.1.1.1 i
private def phi₁ (z : Jet) := z.2.2.1.1.1
private def phi₂ (z : Jet) := z.2.2.1.1.2
private def dif (f : Jet → ℝ) (p : Jet × Jet) := f p.1 - f p.2

private def wavePart (κ : ℝ) (p : Jet × Jet) : ℝ :=
  ∑ k : Fin 10, (dif (wEntry κ k) p * dif (wEntry κ k) p +
    ((∑ i, ∑ j, speedEntry i j p.1 * dif (yEntry i k) p * dif (yEntry j k) p) +
    ∑ i, speedEntry i i p.1 * dif (zEntry i k) p * dif (zEntry i k) p))

private def configPart (p : Jet × Jet) : ℝ :=
  ∑ k, dif (xEntry k) p * dif (xEntry k) p

private def positionPart (p : Jet × Jet) : ℝ :=
  (∑ i, dif (aEntry i) p * dif (aEntry i) p) +
    (dif phi₁ p * dif phi₁ p + dif phi₂ p * dif phi₂ p)

def localEnergy (κ e μ K W : ℝ) (p : Jet × Jet) : ℝ :=
  rel (mat e μ) p.1 p.2 + K * (wavePart κ p + configPart p) + W * positionPart p

section Representation
variable {G : Type} [Fintype G] (T : Shifts G) (h κ e μ : ℝ) (u v : ℝ → Phase G)

private theorem local_wave (t : ℝ) :
    positive T h κ u v t = ∑ i, wavePart κ
      (slots (base h) (J T h) (u t) i, slots (base h) (J T h) (v t) i) := by
  simp only [positive,Repair.Wave.totalEnergy,one_mul,Repair.Wave.energy,Repair.Wave.power,
    Repair.Wave.spatial,Repair.Wave.pair,wavePart,slots_eq]
  rw [sum_comm (s := (univ : Finset G))]
  apply sum_congr rfl
  intro k _
  rw [sum_add_distrib, sum_add_distrib]
  congr 1
  congr 1
  · rw [sum_comm (s := (univ : Finset G))]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    rfl
  · rw [sum_comm]
    rfl

private theorem local_config (t : ℝ) :
    configSq (u t) (v t) = ∑ i, configPart
      (slots (base h) (J T h) (u t) i, slots (base h) (J T h) (v t) i) := by
  simp only [configSq,configPart,slots_eq,EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,
    sq_abs]
  simp only [pow_two]
  rfl

private theorem local_pos (t : ℝ) :
    posSq ((u t).2 - (v t).2) = ∑ i, positionPart
      (slots (base h) (J T h) (u t) i, slots (base h) (J T h) (v t) i) := by
  simp only [posSq,positionPart,slots_eq,pow_two]
  rfl

theorem coupled_eq (K W t : ℝ) :
    coupled T h κ e μ u v K W t =
    ∑ i, localEnergy κ e μ K W
      (slots (base h) (J T h) (u t) i, slots (base h) (J T h) (v t) i) := by
  rw [coupled,augmented,local_wave,local_config T h,local_pos T h]
  simp only [localEnergy,relative,← sum_add_distrib,mul_sum]
end Representation

theorem localEnergy_zero (κ e μ K W : ℝ) (j : Jet) :
    localEnergy κ e μ K W (j,j) = 0 := by
  simp [localEnergy,rel,wavePart,configPart,positionPart,dif]

private def Smooth (f : Jet → ℝ) : Prop :=
  ∀ j, Domain j → ContDiffAt ℝ 3 f j

section Generic
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
private structure JetProperty (D : E → Prop) (f : E × E → ℝ) : Prop where
  smooth : ∀ p : E × E, D p.1 → D p.2 → ContDiffAt ℝ 3 f p
  diag : ∀ j, D j → HasFDerivAt f (0 : (E × E) →L[ℝ] ℝ) (j,j)

variable {D : E → Prop}

private theorem JetProperty.add {f g : E × E → ℝ} (a : JetProperty D f) (b : JetProperty D g) :
    JetProperty D (fun p => f p + g p) := by
  refine ⟨fun p x y => (a.smooth p x y).add (b.smooth p x y), ?_⟩
  intro j hj
  simpa only [add_zero] using (a.diag j hj).fun_add (b.diag j hj)

private theorem JetProperty.scale (c : ℝ) {f : E × E → ℝ} (a : JetProperty D f) :
    JetProperty D (fun p => c * f p) := by
  refine ⟨fun p x y => contDiffAt_const.mul (a.smooth p x y), ?_⟩
  intro j hj
  simpa only [smul_zero] using (a.diag j hj).const_mul c

private theorem good_sum {ι : Type} [Fintype ι] {f : ι → E × E → ℝ}
    (a : ∀ i, JetProperty D (f i)) : JetProperty D (fun p => ∑ i, f i p) := by
  constructor
  · intro p x y
    exact ContDiffAt.sum fun i _ => (a i).smooth _ x y
  · intro j hj
    have H : HasFDerivAt (fun p => ∑ i, f i p)
        (∑ _i : ι, (0 : (E × E) →L[ℝ] ℝ)) (j,j) := by
      exact HasFDerivAt.fun_sum fun i _ => (a i).diag j hj
    simpa only [sum_const_zero] using H

private theorem smooth_dif {f : E → ℝ} (a : ∀ j, D j → ContDiffAt ℝ 3 f j) (p : E × E)
    (x : D p.1) (y : D p.2) : ContDiffAt ℝ 3 (fun p : E × E => f p.1 - f p.2) p := by
  have H : ContDiffAt ℝ 3 (fun t : E × E => t) p := contDiffAt_id
  exact ((a _ x).comp p H.fst).sub ((a _ y).comp p H.snd)

private theorem good_prod {f g : E × E → ℝ}
    (hf : ∀ p : E × E, D p.1 → D p.2 → ContDiffAt ℝ 3 f p)
    (hg : ∀ p : E × E, D p.1 → D p.2 → ContDiffAt ℝ 3 g p)
    (zf : ∀ j, f (j,j) = 0) (zg : ∀ j, g (j,j) = 0) :
    JetProperty D (fun p => f p * g p) := by
  refine ⟨fun p x y => (hf p x y).mul (hg p x y),?_⟩
  intro j hj
  have u := ((hf (j,j) hj hj).differentiableAt (by norm_num)).hasFDerivAt
  have v := ((hg (j,j) hj hj).differentiableAt (by norm_num)).hasFDerivAt
  simpa [zf, zg] using u.fun_mul v

private theorem generic_rel (F₀ : E → ℝ)
    (S₃ : ∀ j, D j → ContDiffAt ℝ 3 F₀ j)
    (S₄ : ∀ j, D j → ContDiffAt ℝ 4 F₀ j) : JetProperty D (fun p => rel F₀ p.1 p.2) := by
  have S (p : E × E) (x : D p.1) (y : D p.2) :
      ContDiffAt ℝ 3 (fun q : E × E => rel F₀ q.1 q.2) p := by
    have H : ContDiffAt ℝ 3 (fun t : E × E => t) p := contDiffAt_id
    have G : ContDiffAt ℝ 3 (grad F₀) p.2 :=
      (S₄ _ y).fderiv_right (by norm_num)
    exact (((S₃ _ x).comp p H.fst).sub ((S₃ _ y).comp p H.snd)).sub
      ((G.comp p H.snd).clm_apply (H.fst.sub H.snd))
  refine ⟨S,?_⟩
  intro j hj
  let F := fun p : E × E => rel F₀ p.1 p.2
  have d : HasFDerivAt F (fderiv ℝ F (j,j)) (j,j) :=
    ((S (j,j) hj hj).differentiableAt (by norm_num)).hasFDerivAt
  have vanish : fderiv ℝ F (j,j) = 0 := by
    apply ContinuousLinearMap.ext
    intro w
    let path := fun s : ℝ => (j,j) + s • w
    have line : HasDerivAt path w 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add (j,j)
    have ez : path 0 = (j,j) := by simp [path]
    have d₁ := d.comp_hasDerivAt_of_eq 0 line ez.symm
    have m₁ : ContDiffAt ℝ 3 F₀ (path 0).1 := by rw [ez]; exact S₃ _ hj
    have m₂ : ContDiffAt ℝ 3 F₀ (path 0).2 := by rw [ez]; exact S₃ _ hj
    have d₂ := rel_deriv F₀ line.fst line.snd m₁ m₂
    have e₀ := d₁.unique d₂
    simpa [ez] using e₀
  rw [vanish] at d
  exact d

end Generic

private abbrev Good (f : Jet × Jet → ℝ) := JetProperty Domain f

private theorem good_sq {f : Jet → ℝ} (a : Smooth f) :
    Good (fun p => dif f p * dif f p) :=
  good_prod (smooth_dif (f:=f) a) (smooth_dif (f:=f) a) (fun _ => sub_self _) (fun _ => sub_self _)

private theorem good_metric (i j : Fin 3) {f g : Jet → ℝ} (a : Smooth f) (b : Smooth g) :
    Good (fun p => speedEntry i j p.1 * dif f p * dif g p) := by
  refine good_prod (f := fun p => speedEntry i j p.1 * dif f p) ?_ (smooth_dif (f:=g) b)
    (fun _ => by rw [dif, sub_self, mul_zero]) (fun _ => sub_self _)
  intro p x y
  have H : ContDiffAt ℝ 3 (fun t : Jet × Jet => t) p := contDiffAt_id
  exact ((Physical.speed_regular _ x.1 i j).comp p H.fst.snd.fst.fst).mul (smooth_dif (f:=f) a p x y)
private theorem good_wave (κ : ℝ) : Good (wavePart κ) := by
  have sw (k : Fin 10) : Smooth (wEntry κ k) := by
    intro j hj
    exact Physical.cd_entry k (reducedJet_order 3 κ j hj)
  have sy (i : Fin 3) (k : Fin 10) : Smooth (yEntry i k) := by
    intro j _
    have H : ContDiffAt ℝ 3 (fun t : Jet => t) j := contDiffAt_id
    exact Physical.cd_entry k (contDiffAt_pi.mp H.snd.fst.snd.snd.fst i)
  have sz (i : Fin 3) (k : Fin 10) : Smooth (zEntry i k) := by
    intro j _
    have H : ContDiffAt ℝ 3 (fun t : Jet => t) j := contDiffAt_id
    exact Physical.cd_entry k (contDiffAt_pi.mp H.snd.fst.snd.snd.snd i)
  exact good_sum fun k => (good_sq (sw k)).add
    ((good_sum fun i => good_sum fun j => good_metric i j (sy i k) (sy j k)).add
      (good_sum fun i => good_metric i i (sz i k) (sz i k)))

private theorem good_config : Good configPart := by
  have sx (k : Fin 10) : Smooth (xEntry k) := by
    intro j _
    have H : ContDiffAt ℝ 3 (fun t : Jet => t) j := contDiffAt_id
    exact Physical.cd_entry k H.snd.fst.fst
  exact good_sum fun k => good_sq (sx k)

private theorem good_position : Good positionPart := by
  have sa (i : Fin 3) : Smooth (aEntry i) := by
    intro j _
    have H : ContDiffAt ℝ 3 (fun t : Jet => t) j := contDiffAt_id
    exact contDiffAt_pi.mp H.snd.snd.snd.fst.fst.fst i
  have s₁ : Smooth phi₁ := by
    intro j _
    have H : ContDiffAt ℝ 3 (fun t : Jet => t) j := contDiffAt_id
    exact H.snd.snd.fst.fst.fst
  have s₂ : Smooth phi₂ := by
    intro j _
    have H : ContDiffAt ℝ 3 (fun t : Jet => t) j := contDiffAt_id
    exact H.snd.snd.fst.fst.snd
  exact (good_sum fun i => good_sq (sa i)).add ((good_sq s₁).add (good_sq s₂))
private theorem mat_four (e μ : ℝ) (j : Jet) (hj : Domain j) :
    ContDiffAt ℝ 4 (mat e μ) j := by
  have E : mat e μ = density 1 e μ - vac 1 := by
    funext x
    simp only [Pi.sub_apply, density_split, add_sub_cancel_left]
  have H : ContDiffAt ℝ 4 (fun t : Jet => t) j := contDiffAt_id
  have g := H.snd.fst
  have v : ContDiffAt ℝ 4 (vac 1) j :=
    Physical.gravity_contDiffAt 1 g.fst g.snd.fst g.snd.snd.fst g.snd.snd.snd hj.1 hj.2
  rw [E]
  exact (smooth_order 4 1 e μ j hj).sub v

private theorem good_local (κ e μ K W : ℝ) : Good (localEnergy κ e μ K W) :=
  ((generic_rel (mat e μ) (mat_smooth e μ) (mat_four e μ)).add (JetProperty.scale K ((good_wave κ).add good_config))).add
    (JetProperty.scale W good_position)

theorem localEnergy_smooth (κ e μ K W : ℝ) (p : Jet × Jet)
    (hx : Domain p.1) (hy : Domain p.2) :
    ContDiffAt ℝ 3 (localEnergy κ e μ K W) p :=
  (good_local κ e μ K W).smooth p hx hy

theorem localEnergy_fderiv (κ e μ K W : ℝ) (j : Jet) (hj : Domain j) :
    fderiv ℝ (localEnergy κ e μ K W) (j,j) = 0 :=
  ((good_local κ e μ K W).diag j hj).fderiv

#print axioms coupled_eq
#print axioms localEnergy_zero
#print axioms localEnergy_smooth
#print axioms localEnergy_fderiv
end EMKG.Full.PositiveStep
