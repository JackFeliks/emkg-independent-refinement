import Physical
import JetVariation

/-!
The four polynomial blocks of the explicit gravitational stencil.
At a fixed configuration X the three independent rescalings are of
momentum, centered jets and complementary jets. The resulting identity
isolates the mixed coefficient, including both gauge driver terms.
-/
noncomputable section
namespace EMKG.Physical
open Finset

def momentumBlock (κ : ℝ) (X P : V) :=
  kinetic κ X P + N P * (-(κ * N X ^ 2 / (2 * vol X) * tr X P) +
    κ * N X ^ 3 / (8 * vol X) * N P) -
  ∑ i, shift P i * (κ * N X ^ 3 / (2 * vol X) * ∑ j, inv X i j * shift P j)

def mixedBlock (X P : V) (Y : I → V) :=
  transport X P Y + N P * (∑ i, shift X i * N (Y i)) +
  ∑ i, shift P i * ((∑ j, shift X j * shift (Y j) i) +
    N X ^ 2 * (∑ j, ∑ k, inv X j k * gamma X Y i j k) -
    N X * (∑ j, inv X i j * N (Y j)))

theorem gravity_blocks (κ : ℝ) (X P : V) (Y Z : I → V) :
    gravity κ X P Y Z = momentumBlock κ X P + mixedBlock X P Y +
      curvature κ X Y + repair κ X Z := by
  unfold gravity driver momentumBlock mixedBlock
  simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
  ring

private theorem scale_sum {J : Type*} [Fintype J] {f g : J → ℝ} {a : ℝ}
    (h : ∀ i, f i = a * g i) : ∑ i, f i = a * ∑ i, g i := by
  rw [mul_sum]
  exact sum_congr rfl fun i _ => h i

theorem q_scale (a : ℝ) (U : V) (i j : I) : q (a • U) i j = a * q U i j := by
  simp only [q, Matrix.of_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem lapse_scale (a : ℝ) (U : V) : N (a • U) = a * N U := by
  simp only [N, PiLp.smul_apply, smul_eq_mul]

theorem shift_scale (a : ℝ) (U : V) (i : I) : shift (a • U) i = a * shift U i := by
  simp only [shift, PiLp.smul_apply, smul_eq_mul]

theorem mix_scale (a : ℝ) (X P : V) (i j : I) :
    mix X (a • P) i j = a * mix X P i j := by
  apply scale_sum
  intro k
  rw [q_scale]
  ring

theorem tr_scale (a : ℝ) (X P : V) : tr X (a • P) = a * tr X P :=
  scale_sum fun i => mix_scale a X P i i

theorem gamma_scale (a : ℝ) (X : V) (Y : I → V) (k i j : I) :
    gamma X (a • Y) k i j = a * gamma X Y k i j := by
  unfold gamma
  rw [← mul_div_assoc]
  congr 1
  apply scale_sum
  intro b
  simp only [Pi.smul_apply, q_scale]
  ring

theorem K_scale (a : ℝ) (X : V) (Y : I → V) (k i j : I) :
    K X (a • Y) k i j = a * K X Y k i j := by
  have h₁ : (∑ u, ∑ v, inv X u v * q ((a • Y) k) u v) =
      a * ∑ u, ∑ v, inv X u v * q (Y k) u v := by
    apply scale_sum
    intro u
    apply scale_sum
    intro v
    simp only [Pi.smul_apply, q_scale]
    ring
  have h₂ : (∑ u, ∑ v, inv X i u * q ((a • Y) k) u v * inv X v j) =
      a * ∑ u, ∑ v, inv X i u * q (Y k) u v * inv X v j := by
    apply scale_sum
    intro u
    apply scale_sum
    intro v
    simp only [Pi.smul_apply, q_scale]
    ring
  unfold K
  rw [h₁, h₂, Pi.smul_apply, lapse_scale]
  ring

theorem L_scale (a : ℝ) (X U : V) (j k : I) :
    L X (a • U) j k = a * L X U j k := by
  apply scale_sum
  intro i
  rw [q_scale]
  ring

theorem kinetic_scale (a κ : ℝ) (X P : V) :
    kinetic κ X (a • P) = a ^ 2 * kinetic κ X P := by
  have h : (∑ i, ∑ j, mix X (a • P) i j * mix X (a • P) j i) =
      a ^ 2 * ∑ i, ∑ j, mix X P i j * mix X P j i := by
    apply scale_sum
    intro i
    apply scale_sum
    intro j
    rw [mix_scale, mix_scale]
    ring
  unfold kinetic
  rw [h, tr_scale]
  ring

theorem momentum_scale (a κ : ℝ) (X P : V) :
    momentumBlock κ X (a • P) = a ^ 2 * momentumBlock κ X P := by
  have hr (i : I) : (∑ j, inv X i j * shift (a • P) j) =
      a * ∑ j, inv X i j * shift P j := by
    apply scale_sum
    intro j
    rw [shift_scale]
    ring
  unfold momentumBlock
  rw [kinetic_scale, lapse_scale, tr_scale, mul_sub]
  congr 1
  · ring
  · apply scale_sum
    intro i
    rw [hr, shift_scale]
    ring

theorem transport_scale (a b : ℝ) (X P : V) (Y : I → V) :
    transport X (a • P) (b • Y) = (a * b) * transport X P Y := by
  apply scale_sum
  intro i
  apply scale_sum
  intro j
  apply scale_sum
  intro k
  simp only [Pi.smul_apply, q_scale, shift_scale]
  ring

theorem mixed_scale (a b : ℝ) (X P : V) (Y : I → V) :
    mixedBlock X (a • P) (b • Y) = (a * b) * mixedBlock X P Y := by
  have hn : (∑ i, shift X i * N ((b • Y) i)) = b * ∑ i, shift X i * N (Y i) := by
    apply scale_sum
    intro i
    simp only [Pi.smul_apply, lapse_scale]
    ring
  unfold mixedBlock
  rw [transport_scale, hn, lapse_scale, mul_add (a * b)]
  congr 1
  · ring
  · apply scale_sum
    intro i
    have h₁ : (∑ j, shift X j * shift ((b • Y) j) i) =
        b * ∑ j, shift X j * shift (Y j) i := by
      apply scale_sum
      intro j
      simp only [Pi.smul_apply, shift_scale]
      ring
    have h₂ : (∑ j, ∑ k, inv X j k * gamma X (b • Y) i j k) =
        b * ∑ j, ∑ k, inv X j k * gamma X Y i j k := by
      apply scale_sum
      intro j
      apply scale_sum
      intro k
      rw [gamma_scale]
      ring
    have h₃ : (∑ j, inv X i j * N ((b • Y) j)) = b * ∑ j, inv X i j * N (Y j) := by
      apply scale_sum
      intro j
      simp only [Pi.smul_apply, lapse_scale]
      ring
    rw [h₁, h₂, h₃, shift_scale]
    ring

theorem curvature_scale (b κ : ℝ) (X : V) (Y : I → V) :
    curvature κ X (b • Y) = b ^ 2 * curvature κ X Y := by
  unfold curvature
  rw [← mul_div_assoc]
  congr 1
  apply scale_sum
  intro i
  apply scale_sum
  intro j
  rw [mul_sub]
  congr 1
  · apply scale_sum
    intro k
    simp only [gamma_scale, K_scale]
    ring
  · rw [mul_left_comm (b ^ 2)]
    congr 1
    apply scale_sum
    intro k
    apply scale_sum
    intro l
    simp only [gamma_scale]
    ring

theorem repair_scale (d κ : ℝ) (X : V) (Z : I → V) :
    repair κ X (d • Z) = d ^ 2 * repair κ X Z := by
  apply scale_sum
  intro i
  have h₁ : (∑ j, ∑ k, L X ((d • Z) i) j k * L X ((d • Z) i) k j) =
      d ^ 2 * ∑ j, ∑ k, L X (Z i) j k * L X (Z i) k j := by
    apply scale_sum
    intro j
    apply scale_sum
    intro k
    simp only [Pi.smul_apply, L_scale]
    ring
  have h₂ : (∑ j, L X ((d • Z) i) j j) = d * ∑ j, L X (Z i) j j := by
    apply scale_sum
    intro j
    simp only [Pi.smul_apply, L_scale]
  have h₃ : (∑ j, ∑ k, q X j k * shift ((d • Z) i) j * shift ((d • Z) i) k) =
      d ^ 2 * ∑ j, ∑ k, q X j k * shift (Z i) j * shift (Z i) k := by
    apply scale_sum
    intro j
    apply scale_sum
    intro k
    simp only [Pi.smul_apply, shift_scale]
    ring
  rw [h₁, h₂, h₃, Pi.smul_apply, lapse_scale]
  ring

theorem gravity_rescale (a b d κ : ℝ) (X P : V) (Y Z : I → V) :
    gravity κ X (a • P) (b • Y) (d • Z) =
      a ^ 2 * momentumBlock κ X P + (a * b) * mixedBlock X P Y +
      b ^ 2 * curvature κ X Y + d ^ 2 * repair κ X Z := by
  rw [gravity_blocks, momentum_scale, mixed_scale, curvature_scale, repair_scale]

theorem mixed_polarization (κ : ℝ) (X P : V) (Y Z : I → V) :
    gravity κ X P Y Z - gravity κ X P (-Y) Z = 2 * mixedBlock X P Y := by
  have h := gravity_rescale 1 (-1) 1 κ X P Y Z
  simp only [one_smul, neg_smul] at h
  rw [h, gravity_blocks]
  ring

abbrev Fibre := V × (I → V) × (I → V)

def fibreDensity (κ : ℝ) (X : V) (U : Fibre) :=
  gravity κ X U.1 U.2.1 U.2.2

def fibreHessian (κ : ℝ) (X : V) :=
  fderiv ℝ (fderiv ℝ (fibreDensity κ X)) 0

theorem fibre_smooth (κ : ℝ) (X : V) (hd : 0 < (q X).det) (hn : 0 < N X) (U : Fibre) :
    ContDiffAt ℝ 3 (fibreDensity κ X) U := by
  exact gravity_contDiffAt (X := fun _ : Fibre => X) (P := fun u => u.1)
    (Y := fun u => u.2.1) (Z := fun u => u.2.2) κ contDiffAt_const
    (by fun_prop) (by fun_prop) (by fun_prop) hd hn

theorem fibre_scale (t κ : ℝ) (X : V) (U : Fibre) :
    fibreDensity κ X (t • U) = t ^ 2 * fibreDensity κ X U := by
  change gravity κ X (t • U.1) (t • U.2.1) (t • U.2.2) = t ^ 2 * gravity κ X U.1 U.2.1 U.2.2
  rw [gravity_rescale, gravity_blocks]
  ring

private theorem ray (U : Fibre) (t : ℝ) :
    HasDerivAt (fun s : ℝ => s • U) U t := by
  simpa only [one_smul] using (hasDerivAt_id' t).smul_const U

theorem fibre_radial (κ : ℝ) (X : V) (hd : 0 < (q X).det) (hn : 0 < N X)
    (U : Fibre) (t : ℝ) :
    fderiv ℝ (fibreDensity κ X) (t • U) U = 2 * t * fibreDensity κ X U := by
  have H := ((fibre_smooth κ X hd hn (t • U)).differentiableAt
    (by norm_num)).hasFDerivAt.comp_hasDerivAt t (ray U t)
  have he : fibreDensity κ X ∘ (fun s : ℝ => s • U) =
      fun s => s ^ 2 * fibreDensity κ X U := funext fun s => fibre_scale s κ X U
  rw [he] at H
  have hp := ((hasDerivAt_id' t).pow 2).mul_const (fibreDensity κ X U)
  simpa using H.unique hp

set_option maxHeartbeats 1500000 in
/-- A genuine continuous bilinear form at zero recovers the full density
on every jet, with no Taylor remainder anywhere on the fibre. -/
theorem hessian_recovers (κ : ℝ) (X : V) (hd : 0 < (q X).det) (hn : 0 < N X)
    (U : Fibre) :
    fibreHessian κ X U U = 2 * fibreDensity κ X U := by
  have h : ContDiffAt ℝ 2 (fderiv ℝ (fibreDensity κ X)) ((0 : ℝ) • U) :=
    (fibre_smooth κ X hd hn _).fderiv_right (by norm_num)
  have H := ((h.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt
    0 (ray U 0)).clm_apply (hasDerivAt_const (0 : ℝ) U)
  have Hp : HasDerivAt (fun t : ℝ => 2 * t * fibreDensity κ X U)
      (2 * fibreDensity κ X U) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul 2).mul_const (fibreDensity κ X U)
  simp only [Function.comp_apply, fibre_radial κ X hd hn, map_zero, add_zero,
    zero_smul] at H
  exact H.unique Hp

theorem hessian_symm (κ : ℝ) (X : V) (hd : 0 < (q X).det) (hn : 0 < N X)
    (U W : Fibre) : fibreHessian κ X U W = fibreHessian κ X W U :=
  ((fibre_smooth κ X hd hn 0).isSymmSndFDerivAt (by norm_num [minSmoothness])).eq _ _

theorem hessian_polarization (κ : ℝ) (X : V) (hd : 0 < (q X).det) (hn : 0 < N X)
    (U W : Fibre) : fibreHessian κ X U W =
      fibreDensity κ X (U + W) - fibreDensity κ X U - fibreDensity κ X W := by
  have H := hessian_recovers κ X hd hn (U + W)
  simp only [map_add, add_apply, hessian_symm κ X hd hn W U,
    hessian_recovers κ X hd hn] at H
  linarith

theorem mixed_hessian (κ : ℝ) (X P : V) (Y : I → V)
    (hd : 0 < (q X).det) (hn : 0 < N X) :
    fibreHessian κ X (P, 0, 0) (0, Y, 0) = mixedBlock X P Y := by
  rw [hessian_polarization κ X hd hn]
  have hp := gravity_rescale 1 0 0 κ X P Y 0
  have hy := gravity_rescale 0 1 0 κ X P Y 0
  have hpy := gravity_rescale 1 1 0 κ X P Y 0
  simp only [zero_smul, one_smul] at hp hy hpy
  simp only [fibreDensity, Prod.fst_add, Prod.snd_add, zero_add, add_zero]
  rw [hpy, hp, hy]
  ring

open scoped RealInnerProductSpace
abbrev Hess := Fibre →L[ℝ] Fibre →L[ℝ] ℝ

def inP : V →L[ℝ] Fibre := (ContinuousLinearMap.id ℝ V).prod 0

def inY (i : I) : V →L[ℝ] Fibre :=
  (0 : V →L[ℝ] V).prod ((ContinuousLinearMap.single ℝ (fun _ : I => V) i).prod 0)

def inZ (i : I) : V →L[ℝ] Fibre :=
  (0 : V →L[ℝ] V).prod ((0 : V →L[ℝ] (I → V)).prod
    (ContinuousLinearMap.single ℝ (fun _ : I => V) i))

def blockAt (l r : V →L[ℝ] Fibre) (H : Hess) : Repair.JetVariation.Op :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v => (InnerProductSpace.toDual ℝ V).symm ((H.flip (r v)).comp l)
    map_add' := by
      intro u v
      rw [map_add, map_add, ContinuousLinearMap.add_comp, map_add]
    map_smul' := by
      intro a v
      simp only [map_smul, ContinuousLinearMap.smul_comp, RingHom.id_apply]
  }

theorem inner_blockAt (l r : V →L[ℝ] Fibre) (H : Hess) (u v : V) :
    ⟪u, blockAt l r H v⟫ = H (l u) (r v) := by
  rw [real_inner_comm]
  exact InnerProductSpace.toDual_symm_apply

def block (l r : V →L[ℝ] Fibre) : Hess →L[ℝ] Repair.JetVariation.Op :=
  LinearMap.toContinuousLinearMap {
    toFun := blockAt l r
    map_add' := by
      intro H G
      apply ContinuousLinearMap.ext
      intro v
      apply ext_inner_left ℝ
      intro u
      simp only [add_apply, inner_add_right, inner_blockAt]
    map_smul' := by
      intro a H
      apply ContinuousLinearMap.ext
      intro v
      apply ext_inner_left ℝ
      intro u
      simp only [RingHom.id_apply, smul_apply, inner_smul_right, inner_blockAt, smul_eq_mul]
  }

theorem inner_block (l r : V →L[ℝ] Fibre) (H : Hess) (u v : V) :
    ⟪u, block l r H v⟫ = H (l u) (r v) := inner_blockAt l r H u v

def coeff (κ : ℝ) : Repair.JetVariation.Coeff where
  K X := block inP inP (fibreHessian κ X)
  M i X := block inP (inY i) (fibreHessian κ X)
  B i j X := block (inY i) (inY j) (fibreHessian κ X)
  C i X := block (inZ i) (inZ i) (fibreHessian κ X)

theorem block_adjoint (l r : V →L[ℝ] Fibre) (κ : ℝ) (X : V)
    (hd : 0 < (q X).det) (hn : 0 < N X) :
    ContinuousLinearMap.adjoint (block l r (fibreHessian κ X)) =
      block r l (fibreHessian κ X) := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℝ
  intro u
  rw [real_inner_comm, ContinuousLinearMap.adjoint_inner_left, inner_block, inner_block]
  exact hessian_symm κ X hd hn _ _

theorem sum_inY (Y : I → V) : (∑ i, inY i (Y i)) = ((0, Y, 0) : Fibre) := by
  let e : (I → V) →L[ℝ] Fibre := (0 : (I → V) →L[ℝ] V).prod
    ((ContinuousLinearMap.id ℝ (I → V)).prod 0)
  have he : (∑ i, Pi.single i (Y i)) = Y := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  have h := congrArg e he
  rw [map_sum] at h
  exact h

theorem repair_split (κ : ℝ) (X : V) (Z : I → V) :
    (∑ i, repair κ X (Pi.single i (Z i))) = repair κ X Z := by
  unfold repair
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj]
    simp [L, q, N, shift]
  · simp

theorem hessian_momentum (κ : ℝ) (X P : V) (hd : 0 < (q X).det) (hn : 0 < N X) :
    fibreHessian κ X (inP P) (inP P) = 2 * momentumBlock κ X P := by
  rw [hessian_recovers κ X hd hn]
  have hp := gravity_rescale 1 0 0 κ X P 0 0
  simp only [one_smul, zero_smul, one_pow, zero_pow (by decide : 2 ≠ 0),
    one_mul, zero_mul, add_zero] at hp
  exact congrArg (fun x : ℝ => 2 * x) hp

theorem hessian_curvature (κ : ℝ) (X : V) (Y : I → V)
    (hd : 0 < (q X).det) (hn : 0 < N X) :
    (∑ i, ∑ j, fibreHessian κ X (inY i (Y i)) (inY j (Y j))) =
      2 * curvature κ X Y := by
  have H := hessian_recovers κ X hd hn (∑ i, inY i (Y i))
  have hy := gravity_rescale 0 1 0 κ X 0 Y 0
  simp only [one_smul, zero_smul, one_pow, zero_pow (by decide : 2 ≠ 0),
    one_mul, zero_mul, add_zero, zero_add] at hy
  rw [sum_inY] at H
  change _ = 2 * gravity κ X 0 Y 0 at H
  rw [hy, ← sum_inY] at H
  have he : fibreHessian κ X (∑ i, inY i (Y i)) =
      ∑ i, fibreHessian κ X (inY i (Y i)) := map_sum _ _ _
  rw [he, _root_.sum_apply] at H
  simp only [map_sum] at H
  exact H

theorem hessian_repair (κ : ℝ) (X : V) (Z : I → V)
    (hd : 0 < (q X).det) (hn : 0 < N X) :
    (∑ i, fibreHessian κ X (inZ i (Z i)) (inZ i (Z i))) =
      2 * repair κ X Z := by
  rw [← repair_split κ X Z, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [hessian_recovers κ X hd hn]
  have hz := gravity_rescale 0 0 1 κ X 0 0 (Pi.single i (Z i))
  simp only [one_smul, zero_smul, one_pow, zero_pow (by decide : 2 ≠ 0),
    one_mul, zero_mul, zero_add] at hz
  exact congrArg (fun x : ℝ => 2 * x) hz

theorem gravity_density (κ : ℝ) (X P : V) (Y Z : I → V)
    (hd : 0 < (q X).det) (hn : 0 < N X) :
    gravity κ X P Y Z = Repair.JetVariation.density (coeff κ) (fun _ => 0) X P Y Z := by
  have hm : (∑ i, fibreHessian κ X (inP P) (inY i (Y i))) = mixedBlock X P Y := by
    rw [← map_sum, sum_inY]
    exact mixed_hessian κ X P Y hd hn
  simp only [Repair.JetVariation.density, coeff, inner_block, hm,
    hessian_momentum κ X P hd hn, hessian_curvature κ X Y hd hn,
    hessian_repair κ X Z hd hn, gravity_blocks]
  ring

#print axioms gravity_blocks
#print axioms gravity_rescale
#print axioms mixed_polarization
#print axioms hessian_recovers
#print axioms hessian_polarization
#print axioms mixed_hessian
#print axioms block_adjoint
#print axioms gravity_density
end EMKG.Physical
