import MetricInverse

/-! A pair of Fourier certificates for the physical determinant. Carry
the size of the perturbation from the constant term separately so the
bound for det(q) - 1 vanishes with the metric perturbation. -/
noncomputable section
namespace EMKG.Uniform.Series
open EMKG.Full EMKG.Physical
open scoped Matrix.Norms.Operator
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

def Twin (s : ℕ) (f g : Spatial → ℂ) (A D : ℝ) : Prop :=
  ∃ u v : Freq → ℂ, (∀ x, synth u x = f x) ∧ (∀ x, synth v x = g x) ∧
    Cap s u A ∧ Cap s v A ∧ Cap s (u-v) D

variable {s : ℕ} {C A B D E r : ℝ} {f g p q' : Spatial → ℂ}

private theorem synth_add {u v : Freq → ℂ} (m : Moment C) (hs : 4 ≤ s)
    (hu : Cap s u A) (hv : Cap s v B) (x : Spatial) :
    synth (u+v) x = synth u x + synth v x := by
  simp only [synth,Pi.add_apply,smul_add]
  exact (hu.absolute m hs x).1.of_norm.tsum_add (hv.absolute m hs x).1.of_norm

theorem Twin.add (h : Twin s f g A D) (k : Twin s p q' B E) (m : Moment C) (hs : 4 ≤ s) :
    Twin s (fun x => f x + p x) (fun x => g x + q' x) (A+B) (D+E) := by
  obtain ⟨u,v,eu,ev,hu,hv,hd⟩ := h
  obtain ⟨a,b,ea,eb,ha,hb,he⟩ := k
  refine ⟨u+a,v+b,fun x => ?_,fun x => ?_,hu.add ha,hv.add hb,?_⟩
  · rw [synth_add m hs hu ha,eu,ea]
  · rw [synth_add m hs hv hb,ev,eb]
  · rw [add_sub_add_comm]
    exact hd.add he

theorem Twin.sub (h : Twin s f g A D) (k : Twin s p q' B E) (m : Moment C) (hs : 4 ≤ s) :
    Twin s (fun x => f x - p x) (fun x => g x - q' x) (A+B) (D+E) := by
  obtain ⟨a,b,ea,eb,ha,hb,he⟩ := k
  have neg : Twin s (fun x => -p x) (fun x => -q' x) B E := by
    refine ⟨-a,-b,fun x => ?_,fun x => ?_,ha.neg,hb.neg,?_⟩
    · dsimp only; rw [← ea x]; simp [synth,tsum_neg]
    · dsimp only; rw [← eb x]; simp [synth,tsum_neg]
    · rw [show -a - -b = -(a-b) by abel]
      exact he.neg
  simpa only [sub_eq_add_neg] using h.add neg m hs

theorem Twin.mul (h : Twin s f g A D) (k : Twin s p q' B E) (m : Moment C)
    (hc : 0 ≤ C) (hs : 4 ≤ s) :
    Twin s (fun x => f x * p x) (fun x => g x * q' x)
      (gain C s*A*B) (gain C s*D*B + gain C s*A*E) := by
  obtain ⟨u,v,eu,ev,hu,hv,hd⟩ := h
  obtain ⟨a,b,ea,eb,ha,hb,he⟩ := k
  let L := ContinuousLinearMap.mul ℝ ℂ
  have ctx : Context L s C := ⟨m,hs,hc,ContinuousLinearMap.opNorm_mul_le _ _⟩
  refine ⟨applyOp L u a,applyOp L v b,fun x => ?_,fun x => ?_,ctx.bound hu ha,
    ctx.bound hv hb,?_⟩
  · dsimp only; rw [← eu x,← ea x]; exact (synth_mul m hs hu ha x).symm
  · dsimp only; rw [← ev x,← eb x]; exact (synth_mul m hs hv hb x).symm
  · have eq : applyOp L u a - applyOp L v b =
        applyOp L (u-v) a + applyOp L v (a-b) := by
      rw [← ctx.diff_left hu hv ha,← ctx.diff hv ha hb]
      abel
    rw [eq]
    exact (ctx.bound hd ha).add (ctx.bound hv he)

private theorem cap_scale {u : Freq → ℂ} (hu : Cap s u A) {k : ℂ} (hk : ‖k‖ ≤ 1) :
    Cap s (k • u) A := by
  refine ⟨hu.1,fun Ω => le_trans ?_ (hu.2 Ω)⟩
  refine Finset.sum_le_sum fun n _ => ?_
  dsimp only
  rw [Pi.smul_apply,norm_smul]
  have hw : 0 ≤ wt s n := by unfold wt; positivity
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) hk) hw) 2

theorem Twin.scale (h : Twin s f g A D) {k : ℂ} (hk : ‖k‖ ≤ 1) :
    Twin s (fun x => k*f x) (fun x => k*g x) A D := by
  obtain ⟨u,v,eu,ev,hu,hv,hd⟩ := h
  have eq (z : Freq → ℂ) (x : Spatial) : synth (k • z) x = k*synth z x := by
    unfold synth
    rw [← smul_eq_mul,← tsum_const_smul'']
    exact tsum_congr fun n => smul_comm (phase x n) k (z n)
  refine ⟨k • u,k • v,fun x => ?_,fun x => ?_,cap_scale hu hk,cap_scale hv hk,?_⟩
  · rw [eq,eu]
  · rw [eq,ev]
  · rw [← smul_sub]
    exact cap_scale hd hk

def radius (G A B : ℝ) := G*A*B+A+B
def variation (G A B D E : ℝ) := G*D*B+G*A*E+D+E

theorem centered_product {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (h : Twin s (fun x => f x-a) (fun x => g x-a) A D)
    (k : Twin s (fun x => p x-b) (fun x => q' x-b) B E)
    (m : Moment C) (hc : 0 ≤ C) (hs : 4 ≤ s) :
    Twin s (fun x => f x*p x - a*b) (fun x => g x*q' x - a*b)
      (radius (gain C s) A B) (variation (gain C s) A B D E) := by
  have H := ((h.mul k m hc hs).add (h.scale hb) m hs).add (k.scale ha) m hs
  have eq (x y : ℂ) : (x-a)*(y-b)+b*(x-a)+a*(y-b) = x*y-a*b := by ring
  simp_rw [eq] at H
  exact H

#print axioms Twin.add
#print axioms Twin.sub
#print axioms Twin.mul
#print axioms Twin.scale
#print axioms centered_product

variable {X Y : Spatial → V} {z w : Freq → Raw}

private theorem cap_entry (hz : Cap s z A) (i : Fin 10) :
    Cap s (fun n => z n i) A := by
  refine ⟨hz.1,fun Ω => le_trans ?_ (hz.2 Ω)⟩
  refine Finset.sum_le_sum fun n _ => ?_
  have hw : 0 ≤ wt s n := by unfold wt; positivity
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) hw) 2

def unitEntry (i j : Fin 3) : ℂ := ((1 : Mat) i j : ℂ)

theorem unit_le (i j : Fin 3) : ‖unitEntry i j‖ ≤ 1 := by
  by_cases h : i = j <;> simp [unitEntry,Matrix.one_apply,h]

private theorem raw_component (m : Moment C) (hs : 4 ≤ s) (h : Cap s z r)
    (ex : RawRep X z) (i j : Fin 3) (x : Spatial) :
    (((if i = j then 1 else Real.sqrt 2 : ℝ) : ℂ))⁻¹ *
      synth (fun n => z n (EMKG.Physical.index i j)) x =
      (q (X x) i j : ℂ) - unitEntry i j := by
  obtain ⟨X₀,h₀,rep⟩ := ex
  have eq : synth (fun n => z n (EMKG.Physical.index i j)) x =
      synth z x (EMKG.Physical.index i j) := by
    let proj : Raw →L[ℂ] ℂ := ContinuousLinearMap.proj (EMKG.Physical.index i j)
    change _ = proj (synth z x)
    unfold synth
    rw [proj.map_tsum (h.absolute m hs x).1.of_norm]
    rfl
  rw [eq,unitEntry,← h₀]
  simp only [q,Matrix.of_apply,Complex.ofReal_div,rep x i j]
  ring

theorem entry_pair (m : Moment C) (hs : 4 ≤ s) (ex : RawRep X z)
    (ey : RawRep Y w) (h : Cap s z r) (h' : Cap s w r) (dh : Cap s (z-w) D)
    (i j : Fin 3) :
    Twin s (fun x => (q (X x) i j : ℂ)-unitEntry i j)
      (fun x => (q (Y x) i j : ℂ)-unitEntry i j) r D := by
  let c := (((if i = j then 1 else Real.sqrt 2 : ℝ) : ℂ))⁻¹
  have hc : ‖c‖ ≤ 1 := by
    unfold c
    rw [norm_inv,Complex.norm_real,Real.norm_eq_abs]
    apply inv_le_one_of_one_le₀
    refine le_trans ?_ (le_abs_self _)
    split_ifs
    · exact le_rfl
    · exact Real.one_le_sqrt.mpr (by norm_num)
  let a := fun n => z n (EMKG.Physical.index i j)
  let b := fun n => w n (EMKG.Physical.index i j)
  have pair : Twin s (synth a) (synth b) r D :=
    ⟨a,b,fun _ => rfl,fun _ => rfl,cap_entry h _,cap_entry h' _,cap_entry dh _⟩
  have aa : (fun x => c*synth a x) = (fun x => (q (X x) i j : ℂ)-unitEntry i j) :=
    funext (raw_component m hs h ex i j)
  have bb : (fun x => c*synth b x) = (fun x => (q (Y x) i j : ℂ)-unitEntry i j) :=
    funext (raw_component m hs h' ey i j)
  rw [← aa,← bb]
  exact pair.scale hc

#print axioms entry_pair

def tripleR (G r : ℝ) := radius G (radius G r r) r
def tripleD (G r D : ℝ) := variation G (radius G r r) r (variation G r r D D) D

def cubic (X : V) (i j k : Fin 3) : ℂ :=
  (q X 0 i : ℂ)*(q X 1 j : ℂ)*(q X 2 k : ℂ) - unitEntry 0 i*unitEntry 1 j*unitEntry 2 k

theorem cubic_pair (m : Moment C) (hc : 0 ≤ C) (hs : 4 ≤ s) (ex : RawRep X z)
    (ey : RawRep Y w) (h : Cap s z r) (h' : Cap s w r) (dh : Cap s (z-w) D)
    (i j k : Fin 3) :
    Twin s (fun x => cubic (X x) i j k) (fun x => cubic (Y x) i j k)
      (tripleR (gain C s) r) (tripleD (gain C s) r D) := by
  have P := entry_pair m hs ex ey h h' dh
  have H := centered_product (unit_le 0 i) (unit_le 1 j) (P 0 i) (P 1 j) m hc hs
  have b : ‖unitEntry 0 i * unitEntry 1 j‖ ≤ 1 :=
    (norm_mul_le _ _).trans (mul_le_one₀ (unit_le _ _) (norm_nonneg _) (unit_le _ _))
  exact centered_product (f:=fun x => (q (X x) 0 i : ℂ)*(q (X x) 1 j : ℂ))
    (g:=fun x => (q (Y x) 0 i : ℂ)*(q (Y x) 1 j : ℂ))
    b (unit_le 2 k) H (P 2 k) m hc hs

theorem det_polynomial (X : V) :
    cubic X 0 1 2 - cubic X 0 2 1 - cubic X 1 0 2 + cubic X 1 2 0 +
      cubic X 2 0 1 - cubic X 2 1 0 = ((q X).det : ℂ) - 1 := by
  simp [cubic,unitEntry,Matrix.det_fin_three]
  ring

/-- Sobolev estimates on both determinant perturbations and their
difference. No smallness hypothesis or invertibility enters here. -/
theorem determinant_pair (m : Moment C) (hc : 0 ≤ C) (hs : 4 ≤ s) (ex : RawRep X z)
    (ey : RawRep Y w) (h : Cap s z r) (h' : Cap s w r) (dh : Cap s (z-w) D) :
    Twin s (fun x => ((q (X x)).det : ℂ)-1) (fun x => ((q (Y x)).det : ℂ)-1)
      (6*tripleR (gain C s) r) (6*tripleD (gain C s) r D) := by
  have p := cubic_pair m hc hs ex ey h h' dh
  have q₁ := (p 0 1 2).sub (p 0 2 1) m hs
  have q₂ := (q₁.sub (p 1 0 2) m hs).add (p 1 2 0) m hs
  have q₃ := (q₂.add (p 2 0 1) m hs).sub (p 2 1 0) m hs
  have six (a : ℝ) : a+a+a+a+a+a = 6*a := by ring
  simpa only [det_polynomial,six] using q₃

theorem triple_bounds (G r D : ℝ) :
    tripleR G r = 3*r + 3*G*r^2 + G^2*r^3 ∧ tripleD G r D = 3*(1+G*r)^2*D := by
  unfold tripleR tripleD radius variation
  constructor <;> ring

#print axioms cubic_pair
#print axioms det_polynomial
#print axioms determinant_pair
#print axioms triple_bounds

end EMKG.Uniform.Series
