import BianchiVolumeForm

/-! Conservation of the mixed Einstein tensor and the corresponding
weight-one symmetric contravariant residual in a coordinate chart. -/
noncomputable section
namespace EMKG.Full.Geometry.Subsidiary
open scoped Matrix ContDiff
open Set
set_option maxHeartbeats 1600000

def traceTensor (f : Field) : Tensor := fun a b => if a=b then f else 0

def einsteinMixed (U : TwoForm) : Tensor := mixedRicci U - traceTensor (fun z => scalarRicci U z / 2)

def divMixed (Γ : Index → EndField) (P : Tensor) (j : Index) (z : SpaceTime) :=
  ∑ a, mixedD Γ P a a j z

theorem smoothMixedRicci {U : TwoForm} (h : ∀ i j, smoothEnd (U i j)) (a b : Index) :
    ContDiff ℝ ∞ (mixedRicci U a b) := ContDiff.sum fun k _ => h k b k a

theorem smoothScalarRicci {U : TwoForm} (h : ∀ i j, smoothEnd (U i j)) :
    ContDiff ℝ ∞ (scalarRicci U) := ContDiff.sum fun k _ => smoothMixedRicci h k k

theorem smoothTraceTensor {f : Field} (hf : ContDiff ℝ ∞ f) (a b : Index) :
    ContDiff ℝ ∞ (traceTensor f a b) := by
  by_cases h : a=b
  · simpa only [traceTensor,if_pos h] using hf
  · unfold traceTensor; rw [if_neg h]; exact contDiff_const (c := (0:ℝ))

theorem smoothEinsteinMixed {U : TwoForm} (h : ∀ i j, smoothEnd (U i j)) (a b : Index) :
    ContDiff ℝ ∞ (einsteinMixed U a b) := (smoothMixedRicci h a b).sub
      (smoothTraceTensor ((smoothScalarRicci h).div_const 2) a b)

private theorem partial_sub {f g : Field} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (i : Index) (z : SpaceTime) :
    coordD i (f-g) z = coordD i f z - coordD i g z := by
  rw [coordD_fderiv i (hf.sub hg),coordD_fderiv i hf,coordD_fderiv i hg,
    ((hf z).hasFDerivAt.sub (hg z).hasFDerivAt).fderiv]
  rfl

theorem divMixed_sub (Γ : Index → EndField) {P S : Tensor}
    (hp : ∀ a b, Differentiable ℝ (P a b)) (hs : ∀ a b, Differentiable ℝ (S a b))
    (j : Index) (z : SpaceTime) :
    divMixed Γ (P-S) j z = divMixed Γ P j z - divMixed Γ S j z := by
  simp only [divMixed,mixedD,Pi.sub_apply,partial_sub (hp _ _) (hs _ _),mul_sub,
    Finset.sum_sub_distrib,Finset.sum_add_distrib]
  ring

theorem divMixed_trace (Γ : Index → EndField) (f : Field) (j : Index) (z : SpaceTime) :
    divMixed Γ (traceTensor f) j z = coordD j f z := by
  have part (a : Index) :
      coordD a (traceTensor f a j) z = if a=j then coordD a f z else 0 := by
    by_cases h : a=j
    · simp [traceTensor,h]
    · cases a <;> simp [traceTensor,h,coordD]
  have val (a b) : traceTensor f a b z = if a=b then f z else 0 := by
    by_cases h : a=b <;> simp [traceTensor,h]
  simp only [divMixed,mixedD,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  simp_rw [part,val]
  simp [-Fintype.sum_option,mul_ite]

/-- Covariant conservation obtained from the two contractions of curvature. -/
theorem einstein_divMixed {Γ : Index → EndField} (hΓ : ∀ i, smoothEnd (Γ i))
    {Q : EndField} (hQ : smoothEnd Q) (hc : ParallelInverse Γ Q) (hs : trans Q = Q)
    (ht : TorsionFree Γ) (j : Index) (z : SpaceTime) :
    divMixed Γ (einsteinMixed (raisedCurvature Γ Q)) j z = 0 := by
  let U := raisedCurvature Γ Q
  have hu (i k) : smoothEnd (U i k) := (smoothCurvature hΓ i k).mul hQ
  have ds := smoothScalarRicci hu
  have d := ds.differentiable (by simp)
  have he := twice_contracted hΓ hQ hc hs ht j z
  change 2*divMixed Γ (mixedRicci U) j z = coordD j (scalarRicci U) z at he
  unfold einsteinMixed
  change divMixed Γ (mixedRicci U - traceTensor (fun w => scalarRicci U w/2)) j z = 0
  rw [divMixed_sub Γ (fun a b => (smoothMixedRicci hu a b).differentiable (by simp))
    (fun a b => (smoothTraceTensor (ds.div_const 2) a b).differentiable (by simp)), divMixed_trace]
  have hd : coordD j (fun w => scalarRicci U w/2) z = coordD j (scalarRicci U) z/2 := by
    simp only [div_eq_mul_inv]
    rw [coordD_product (f := scalarRicci U) (g := fun _ => (2:ℝ)⁻¹) d (differentiable_const _)]
    have hzero : coordD j (fun _ => (2:ℝ)⁻¹) z = 0 := by cases j <;> simp [coordD]
    rw [hzero,mul_zero,add_zero]
  rw [hd]; linarith

/-- Coordinate derivative of the positive volume, written without a logarithm. -/
def VolumeTrace (Γ : Index → EndField) (v : Field) : Prop :=
  ∀ i z, coordD i v z = v z * ∑ a, Γ a z a i

/-- The conservative mixed-index form, valid without raising the second index. -/
theorem volume_divMixed (Γ : Index → EndField) (v : Field) (P : Tensor)
    (hv : Differentiable ℝ v) (hp : ∀ a b, Differentiable ℝ (P a b))
    (htrace : VolumeTrace Γ v) (j : Index) (z : SpaceTime) :
    (∑ a, coordD a (fun w => v w * P a j w) z) -
      (∑ a, ∑ l, Γ a z l j * (v z * P a l z)) = v z * divMixed Γ P j z := by
  have tr (i : Index) := htrace i z
  simp only [coordD_product hv (hp _ _),divMixed,mixedD,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,mul_add,mul_sub,Finset.mul_sum]
  have swap : (∑ a, (v z * ∑ l, Γ l z l a) * P a j z) =
      ∑ a, ∑ l, v z * (Γ a z a l * P l j z) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => by
      simp only [Finset.mul_sum,Finset.sum_mul,mul_assoc]
  simp_rw [tr]
  rw [swap]
  simp_rw [mul_left_comm (Γ _ z _ _) (v z) _]
  ring

theorem einstein_volume_conservation {Γ : Index → EndField} (hΓ : ∀ i, smoothEnd (Γ i))
    {Q : EndField} (hQ : smoothEnd Q) (hc : ParallelInverse Γ Q) (hs : trans Q = Q)
    (ht : TorsionFree Γ) (v : Field) (hv : Differentiable ℝ v) (htrace : VolumeTrace Γ v)
    (j : Index) (z : SpaceTime) :
    (∑ a, coordD a (fun w => v w * einsteinMixed (raisedCurvature Γ Q) a j w) z) -
      (∑ a, ∑ l, Γ a z l j * (v z * einsteinMixed (raisedCurvature Γ Q) a l z)) = 0 := by
  have hu (i k) : smoothEnd (raisedCurvature Γ Q i k) := (smoothCurvature hΓ i k).mul hQ
  exact (volume_divMixed Γ v (einsteinMixed (raisedCurvature Γ Q)) hv
    (fun a b => (smoothEinsteinMixed hu a b).differentiable (by simp)) htrace j z).trans
    (by rw [einstein_divMixed hΓ hQ hc hs ht,mul_zero])

def tensorOf (g : EndField) : Tensor := fun a b z => g z a b

def raisedDensity (v : Field) (Q : EndField) (P : Tensor) : Tensor :=
  fun a b z => v z * ∑ k, P a k z * Q z k b

theorem mixed_raisedDensity {g Q : EndField} (hinv : g*Q = 1) (v : Field) (P : Tensor)
    (a j : Index) : mixed (tensorOf g) (raisedDensity v Q P) a j = fun z => v z * P a j z := by
  funext z
  let M : Matrix Index Index ℝ := fun i k => P i k z
  have inv : Q z * g z = 1 := congrFun (invert_left hinv) z
  unfold mixed raisedDensity tensorOf
  simp only [mul_assoc,← Finset.mul_sum]
  apply congrArg (v z * ·)
  change ((M*Q z)*g z) a j = M a j
  rw [mul_assoc,inv,mul_one]

private theorem density_metric_term {g Q : EndField} (hg : trans g = g) (hinv : g*Q = 1)
    (D : Tensor) (j : Index) (z : SpaceTime) (hs : ∀ a b, D a b z = D b a z) :
    (∑ a, ∑ l, leviCivita g Q a z l j * mixed (tensorOf g) D a l z) =
    (∑ a, ∑ b, D a b z * coordD j (tensorOf g a b) z)/2 := by
  let Γ := leviCivita g Q
  have lower (a b : Index) : (∑ l, g z b l * Γ a z l j) = firstChristoffel g a z b j := by
    have e : g * Γ a = firstChristoffel g a := by unfold Γ leviCivita; rw [← mul_assoc,hinv,one_mul]
    exact congrArg (fun F : EndField => F z b j) e
  have swap (a : Index) :
      (∑ l, Γ a z l j * mixed (tensorOf g) D a l z) =
        ∑ b, D a b z * firstChristoffel g a z b j := by
    unfold mixed tensorOf
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    rw [← lower,Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  change (∑ a, ∑ l, Γ a z l j * mixed (tensorOf g) D a l z) =
    (∑ a, ∑ b, D a b z * md j g z a b)/2
  simp_rw [swap]
  have symd (a b : Index) : md j g z b a = md j g z a b :=
    congrArg (fun F : EndField => F z a b) (symmetric_md hg j)
  have terms (a b : Index) : 2*(D a b z * firstChristoffel g a z b j) =
      D a b z*md a g z b j + D a b z*md j g z a b - D a b z*md b g z a j := by
    unfold firstChristoffel
    rw [symd a b]
    ring
  have tr : (∑ a, ∑ b, D a b z*md a g z b j) =
      ∑ a, ∑ b, D a b z*md b g z a j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hs b a]
  have e := Finset.sum_congr (s₁ := Finset.univ) rfl (fun a _ =>
    Finset.sum_congr (s₁ := Finset.univ) rfl (fun b _ => terms a b))
  simp only [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib,tr] at e
  linarith

/-- Densitization and lowering of the free divergence index. -/
theorem divergence_raisedDensity {g Q : EndField} (hg : trans g = g) (hinv : g*Q = 1)
    (v : Field) (P : Tensor) (hv : Differentiable ℝ v) (hp : ∀ a b, Differentiable ℝ (P a b))
    (htrace : VolumeTrace (leviCivita g Q) v) (j : Index) (z : SpaceTime)
    (hs : ∀ a b, raisedDensity v Q P a b z = raisedDensity v Q P b a z) :
    divergence (tensorOf g) (raisedDensity v Q P) j z = v z * divMixed (leviCivita g Q) P j z := by
  unfold divergence
  rw [← density_metric_term hg hinv _ j z hs]
  simp_rw [mixed_raisedDensity hinv]
  exact volume_divMixed _ v P hv hp htrace j z

theorem canonical_volumeTrace {g Q : EndField} (hg : smoothEnd g) (hs : trans g = g)
    (inv : g*Q = 1) (hl : ∀ z, (g z).det < 0) : VolumeTrace (leviCivita g Q) (lorentzVolume g) := by
  intro i z
  rw [volume_trace hg hs inv hl]
  congr 1
  exact Finset.sum_congr rfl fun a _ => leviCivita_torsionFree hs Q i a z a

def einsteinOf (g Q : EndField) := einsteinMixed (raisedCurvature (leviCivita g Q) Q)

theorem einsteinOf_smooth {g Q : EndField} (hg : smoothEnd g) (hQ : smoothEnd Q) (a b : Index) :
    ContDiff ℝ ∞ (einsteinOf g Q a b) := smoothEinsteinMixed
      (fun i k => (smoothCurvature (smooth_leviCivita hg hQ) i k).mul hQ) a b

def residualDensity (g Q : EndField) (M : Tensor) : Tensor :=
  raisedDensity (lorentzVolume g) Q (einsteinOf g Q - M)

theorem residualDensity_differentiable {g Q : EndField} (hg : smoothEnd g) (hQ : smoothEnd Q)
    (hl : ∀ z, (g z).det < 0) {M : Tensor} (hm : ∀ a b, Differentiable ℝ (M a b)) (a b : Index) :
    Differentiable ℝ (residualDensity g Q M a b) := by
  apply (lorentzVolume_differentiable hg hl).mul
  exact Differentiable.fun_sum fun k _ => (((einsteinOf_smooth hg hQ a k).differentiable
    (by simp)).sub (hm a k)).mul ((hQ k b).differentiable (by simp))

/-- The only divergence on the right is the prescribed matter source. -/
theorem residual_divergence {g Q : EndField} (hg : smoothEnd g) (hQ : smoothEnd Q)
    (hs : trans g = g) (inv : g*Q = 1) (hl : ∀ z, (g z).det < 0)
    {M : Tensor} (hm : ∀ a b, Differentiable ℝ (M a b)) (j : Index) (z : SpaceTime)
    (sym : ∀ a b, residualDensity g Q M a b z = residualDensity g Q M b a z) :
    divergence (tensorOf g) (residualDensity g Q M) j z =
      -(lorentzVolume g z) * divMixed (leviCivita g Q) M j z := by
  let Γ := leviCivita g Q
  have E := einstein_divMixed (smooth_leviCivita hg hQ) hQ (leviCivita_inverse_parallel hg hQ hs inv)
    (symmetric_inverse hs inv) (leviCivita_torsionFree hs Q) j z
  have hE (a b) := (einsteinOf_smooth hg hQ a b).differentiable (by simp)
  have hc := divergence_raisedDensity hs inv (lorentzVolume g) (einsteinOf g Q-M)
    (lorentzVolume_differentiable hg hl) (fun a b => (hE a b).sub (hm a b))
    (canonical_volumeTrace hg hs inv hl) j z sym
  change divMixed Γ (einsteinOf g Q) j z = 0 at E
  change _ = _ * divMixed Γ (einsteinOf g Q - M) j z at hc
  rw [divMixed_sub Γ hE hm,E,zero_sub,mul_neg,← neg_mul] at hc
  exact hc

/-- Composition with propagation for a zero-shift metric with spatially
constant lapse. The source M includes its coupling to the Einstein tensor. -/
theorem geometric_normal_propagation (N : ℝ → ℝ) (q : SpaceTime → Matrix Axis Axis ℝ)
    {g Q : EndField} (chart : tensorOf g = metric N q)
    (hg : smoothEnd g) (hQ : smoothEnd Q) (hs : trans g = g) (inv : g*Q = 1)
    (hl : ∀ z, (g z).det < 0) {M : Tensor} (hm : ∀ a b, Differentiable ℝ (M a b))
    (τ : ℝ) (hN : Differentiable ℝ N)
    (hq : ∀ x i j, Differentiable ℝ (fun s => q (s,x) i j))
    (pos : ∀ t ∈ Icc 0 τ, 0 < N t) (nondeg : ∀ t ∈ Icc 0 τ, ∀ x, (q (t,x)).det ≠ 0)
    (sym : ∀ z a b, residualDensity g Q M a b z = residualDensity g Q M b a z)
    (matter : ∀ t ∈ Icc 0 τ, ∀ x j, divMixed (leviCivita g Q) M j (t,x) = 0)
    (spatial : ∀ t ∈ Icc 0 τ, ∀ x i j, residualDensity g Q M (some i) (some j) (t,x) = 0)
    (initial : normalZero (residualDensity g Q M) 0) :
    ∀ t ∈ Icc 0 τ, normalZero (residualDensity g Q M) t := by
  have line (x : Spatial) : Differentiable ℝ (fun s : ℝ => (s,x)) :=
    differentiable_id.prodMk (differentiable_const _)
  apply normal_propagation N q _ τ hN hq (fun x a b =>
    (residualDensity_differentiable hg hQ hl hm a b).comp (line x)) pos nondeg
    (fun z i => sym z (some i) none) spatial _ initial
  intro t ht x j
  rw [← chart,residual_divergence hg hQ hs inv hl hm _ _ (sym _),matter t ht,mul_zero]

#print axioms geometric_normal_propagation
#print axioms einstein_divMixed
#print axioms einstein_volume_conservation
#print axioms divergence_raisedDensity
end EMKG.Full.Geometry.Subsidiary
