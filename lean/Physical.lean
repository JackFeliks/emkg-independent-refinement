import Mathlib

/-! The three-dimensional gravitational density in orthonormal coordinates
for the Frobenius pairing. The last four coordinates represent lapse and
shift, or their conjugate momenta. Y = D X and Z = R X are independent
arguments of a local function. No inverse-mesh factor occurs in it. -/
noncomputable section
namespace EMKG.Physical
abbrev V := EuclideanSpace ℝ (Fin 10)
abbrev I := Fin 3
abbrev Mat := Matrix I I ℝ
abbrev GJet := V × V × (I → V) × (I → V)

def index (i j : I) : Fin 10 :=
  if i = j then ⟨i.val, by omega⟩
  else if i.val + j.val = 1 then 3 else if i.val + j.val = 2 then 4 else 5
def q (X : V) : Mat :=
  Matrix.of fun i j => X (index i j) / (if i = j then 1 else Real.sqrt 2)
def N (X : V) : ℝ := X 6
def shift (X : V) (i : I) : ℝ := X ⟨i.val + 7, by omega⟩
def inv (X : V) (i j : I) : ℝ := (q X)⁻¹ i j
def vol (X : V) : ℝ := Real.sqrt (q X).det
def mix (X P : V) (i j : I) := ∑ k, q X i k * q P k j
def tr (X P : V) := ∑ i, mix X P i i
def kinetic (κ : ℝ) (X P : V) : ℝ :=
  N X * κ / vol X * ((∑ i, ∑ j, mix X P i j * mix X P j i) - tr X P ^ 2 / 2)
def gamma (X : V) (Y : I → V) (k i j : I) : ℝ :=
  (∑ a, inv X k a * (q (Y i) j a + q (Y j) i a - q (Y a) i j)) / 2
def K (X : V) (Y : I → V) (k i j : I) : ℝ :=
  N (Y k) * vol X * inv X i j + N X * vol X *
  ((∑ a, ∑ b, inv X a b * q (Y k) a b) / 2 * inv X i j -
    ∑ a, ∑ b, inv X i a * q (Y k) a b * inv X b j)
def curvature (κ : ℝ) (X : V) (Y : I → V) : ℝ :=
  (∑ i, ∑ j, ((∑ k, (gamma X Y k i j * K X Y k i j - gamma X Y k i k * K X Y j i j)) -
    N X * vol X * inv X i j * ∑ k, ∑ l,
      (gamma X Y k k l * gamma X Y l i j - gamma X Y k j l * gamma X Y l i k))) / κ
def transport (X P : V) (Y : I → V) : ℝ :=
  ∑ i, ∑ j, ∑ k, q P i j * (shift X k * q (Y k) i j +
    q X k j * shift (Y i) k + q X i k * shift (Y j) k)
def driver (κ : ℝ) (X P : V) (Y : I → V) : ℝ :=
  N P * ((∑ i, shift X i * N (Y i)) - κ * N X ^ 2 / (2 * vol X) * tr X P +
    κ * N X ^ 3 / (8 * vol X) * N P) +
  ∑ i, shift P i * ((∑ j, shift X j * shift (Y j) i) +
    N X ^ 2 * (∑ j, ∑ k, inv X j k * gamma X Y i j k) -
    N X * (∑ j, inv X i j * N (Y j)) -
    κ * N X ^ 3 / (2 * vol X) * ∑ j, inv X i j * shift P j)
def L (X U : V) (j k : I) := ∑ a, inv X j a * q U a k
def repair (κ : ℝ) (X : V) (Z : I → V) : ℝ :=
  ∑ i, vol X * inv X i i / (2 * κ) *
    (N X * ((∑ j, ∑ k, L X (Z i) j k * L X (Z i) k j) / 2 -
      (∑ j, L X (Z i) j j) ^ 2 / 4) - (∑ j, L X (Z i) j j) * N (Z i) +
      (N (Z i) ^ 2 - ∑ j, ∑ k, q X j k * shift (Z i) j * shift (Z i) k) / N X)
def gravity (κ : ℝ) (X P : V) (Y Z : I → V) : ℝ :=
  kinetic κ X P + curvature κ X Y + transport X P Y + driver κ X P Y + repair κ X Z

variable {n : WithTop ENat} {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  {X P : A → V} {Y Z : A → I → V} {z : A}

theorem cd_entry (a : Fin 10) (hx : ContDiffAt ℝ n X z) :
    ContDiffAt ℝ n (fun t => X t a) z :=
  (EuclideanSpace.proj a : V →L[ℝ] ℝ).contDiff.contDiffAt.comp z hx

theorem cd_q (hx : ContDiffAt ℝ n X z) (i j : I) :
    ContDiffAt ℝ n (fun t => q (X t) i j) z :=
  (cd_entry (index i j) hx).div_const _
theorem cd_shift (hx : ContDiffAt ℝ n X z) (i : I) :
    ContDiffAt ℝ n (fun t => shift (X t) i) z := cd_entry _ hx
theorem cd_N (hx : ContDiffAt ℝ n X z) :
    ContDiffAt ℝ n (fun t => N (X t)) z := cd_entry _ hx

theorem cd_det {M : A → Mat} (h : ∀ i j, ContDiffAt ℝ n (fun t => M t i j) z) :
    ContDiffAt ℝ n (fun t => (M t).det) z := by
  simp only [Matrix.det_fin_three]
  fun_prop

theorem cd_inv (hx : ContDiffAt ℝ n X z) (hd : 0 < (q (X z)).det) (i j : I) :
    ContDiffAt ℝ n (fun t => inv (X t) i j) z := by
  simp only [inv, Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  refine ((cd_det (M := fun t => q (X t)) (cd_q hx)).inv hd.ne').mul ?_
  apply cd_det
  intro a b
  by_cases ha : a = j
  · simp only [ha, Matrix.updateRow_self]
    exact contDiffAt_const
  · simp only [Matrix.updateRow_ne ha]
    exact cd_q hx _ _

theorem cd_vol (hx : ContDiffAt ℝ n X z) (hd : 0 < (q (X z)).det) :
    ContDiffAt ℝ n (fun t => vol (X t)) z :=
  (cd_det (M := fun t => q (X t)) (cd_q hx)).sqrt hd.ne'

set_option maxHeartbeats 2400000 in
theorem gravity_contDiffAt (κ : ℝ) (hx : ContDiffAt ℝ n X z)
    (hp : ContDiffAt ℝ n P z) (hy : ContDiffAt ℝ n Y z) (hz : ContDiffAt ℝ n Z z)
    (hd : 0 < (q (X z)).det) (hn : 0 < N (X z)) :
    ContDiffAt ℝ n (fun t => gravity κ (X t) (P t) (Y t) (Z t)) z := by
  have hq := cd_q hx
  have hi := cd_inv hx hd
  have hv := cd_vol hx hd
  have hvp : 0 < vol (X z) := Real.sqrt_pos.mpr hd
  have hN := cd_N hx
  have hβ := cd_shift hx
  have hπ := cd_q hp
  have hs := cd_N hp
  have hr := cd_shift hp
  have hyq (a : I) := cd_q (contDiffAt_pi.mp hy a)
  have hyN (a : I) := cd_N (contDiffAt_pi.mp hy a)
  have hyβ (a : I) := cd_shift (contDiffAt_pi.mp hy a)
  have hzq (a : I) := cd_q (contDiffAt_pi.mp hz a)
  have hzN (a : I) := cd_N (contDiffAt_pi.mp hz a)
  have hzβ (a : I) := cd_shift (contDiffAt_pi.mp hz a)
  have hm (i j : I) : ContDiffAt ℝ n (fun t => mix (X t) (P t) i j) z := by
    unfold mix
    fun_prop
  have ht : ContDiffAt ℝ n (fun t => tr (X t) (P t)) z := by
    unfold tr
    fun_prop
  have hg (a i j : I) : ContDiffAt ℝ n (fun t => gamma (X t) (Y t) a i j) z := by
    unfold gamma
    fun_prop
  have hK (a i j : I) : ContDiffAt ℝ n (fun t => K (X t) (Y t) a i j) z := by
    unfold K
    fun_prop
  have hL (a i j : I) : ContDiffAt ℝ n (fun t => L (X t) (Z t a) i j) z := by
    unfold L
    fun_prop
  unfold gravity kinetic curvature transport driver repair
  fun_prop (disch := first | assumption | positivity)

end EMKG.Physical
