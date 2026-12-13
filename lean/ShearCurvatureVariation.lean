import ShearCurvatureAlgebra
import IntegralVariation

/-! Local differential of the spatial gravity term, retaining all metric, lapse
and derivative directions. A vanishing background derivative in a coordinate
direction makes the K variation in that direction purely linear in the varied jet. -/
noncomputable section
namespace EMKG.Full.Geometry.Shear
open Physical ScalarVariation
open scoped Matrix ContDiff
set_option maxHeartbeats 1800000

section Regularity
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ENat} {X : E → V} {Y : E → Axis → V} {z : E}

theorem gammaRegular (hx : ContDiffAt ℝ n X z) (hy : ContDiffAt ℝ n Y z)
    (hd : 0 < (q (X z)).det) (k i j : Axis) :
    ContDiffAt ℝ n (fun t => gamma (X t) (Y t) k i j) z := by
  have inv' := cd_inv hx hd
  have q' (a : Axis) := cd_q (contDiffAt_pi.mp hy a)
  unfold gamma
  fun_prop

theorem KRegular (hx : ContDiffAt ℝ n X z) (hy : ContDiffAt ℝ n Y z)
    (hd : 0 < (q (X z)).det) (k i j : Axis) :
    ContDiffAt ℝ n (fun t => K (X t) (Y t) k i j) z := by
  have inv' := cd_inv hx hd
  have v := cd_vol hx hd
  have l := cd_N hx
  have q' (a : Axis) := cd_q (contDiffAt_pi.mp hy a)
  have n' (a : Axis) := cd_N (contDiffAt_pi.mp hy a)
  unfold K
  fun_prop

theorem curvatureRegular (κ : ℝ) (hx : ContDiffAt ℝ n X z) (hy : ContDiffAt ℝ n Y z)
    (hd : 0 < (q (X z)).det) : ContDiffAt ℝ n (fun t => curvature κ (X t) (Y t)) z := by
  have g := gammaRegular hx hy hd
  have k := KRegular hx hy hd
  have inv' := cd_inv hx hd
  have v := cd_vol hx hd
  have l := cd_N hx
  unfold curvature
  fun_prop
end Regularity

theorem K_tangent_zero_slot (X H : V) (Y DY : Axis → V) (k i j : Axis)
    (h : Y k = 0) (hd : 0 < (q X).det) :
    HasDerivAt (fun r : ℝ => K (X+r • H) (fun a => Y a+r • DY a) k i j) (K X DY k i j) 0 := by
  let L : ℝ → V := fun r => X+r • H
  have dl : ContDiff ℝ ∞ L := by dsimp [L]; fun_prop
  have lin (r : ℝ) : K (L r) (fun a => Y a+r • DY a) k i j = r * K (L r) DY k i j := by
    have qlin (u v : Axis) : q (r • DY k) u v = r * q (DY k) u v := by simp [q,mul_div_assoc]
    have nlin : N (r • DY k) = r*N (DY k) := rfl
    have t : (∑ a, ∑ b, inv (L r) a b * (r*q (DY k) a b)) =
        r*(∑ a, ∑ b, inv (L r) a b*q (DY k) a b) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    have m : (∑ a, ∑ b, inv (L r) i a * (r*q (DY k) a b) * inv (L r) b j) =
        r*(∑ a, ∑ b, inv (L r) i a*q (DY k) a b*inv (L r) b j) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    simp only [K,h,zero_add,nlin,qlin,t,m]
    ring
  have hd' : 0 < (q (L 0)).det := by simpa [L] using hd
  have hK := (KRegular dl.contDiffAt (contDiffAt_const (c := DY)) hd' k i j).differentiableAt (by simp)
  rw [funext lin]
  exact ((hasDerivAt_id' (0:ℝ)).fun_mul hK.hasDerivAt).congr_deriv (by simp [L])

theorem gamma_symmetric (X : V) (Y : Axis → V) (k i j : Axis) : gamma X Y k i j = gamma X Y k j i := by
  have h (a : Axis) : q (Y a) i j = q (Y a) j i :=
    congrFun (congrFun (q_symmetric (Y a)) j) i
  simp only [gamma,h]
  congr 1
  exact Finset.sum_congr rfl fun a _ => by ring

/-- Instantiates the symbolic variation on actual differentiable coefficient curves. -/
theorem curvature_variation_of_polynomial (κ : ℝ) (X H : V) (Y DY : Axis → V)
    (hd : 0 < (q X).det) (v : ℝ)
    (reduce : ∀ (G T : Axis → Axis → Axis → ScalarVariation) (W : Axis → Axis → ScalarVariation),
      (∀ k i j,(G k i j).value=gamma X Y k i j) →
      (∀ k i j,(T k i j).value=K X Y k i j) →
      (∀ i j,(W i j).value=N X * vol X * inv X i j) →
      (∀ k i j,(G k i j).slope=(G k j i).slope) →
      (∀ k i j,Y k=0 → (T k i j).slope=K X DY k i j) → (curvaturePolynomial G T W).slope=v) :
    HasDerivAt (fun r : ℝ => curvature κ (X+r • H) (fun a=>Y a+r • DY a)) (v/κ) 0 := by
  let L := fun r : ℝ => X+r • H
  let M := fun (r:ℝ) (a:Axis) => Y a+r • DY a
  have dl : ContDiff ℝ ∞ L := by dsimp [L]; fun_prop
  have dm : ContDiff ℝ ∞ M := contDiff_pi.mpr fun _ => by dsimp [M]; fun_prop
  have hd' : 0 < (q (L 0)).det := by simpa [L] using hd
  let G (k i j : Axis) := ofDifferentiable _ ((gammaRegular dl.contDiffAt dm.contDiffAt hd' k i j).differentiableAt (by simp))
  let T (k i j : Axis) := ofDifferentiable _ ((KRegular dl.contDiffAt dm.contDiffAt hd' k i j).differentiableAt (by simp))
  let W (i j : Axis) := ofDifferentiable _ ((((cd_N dl.contDiffAt).mul (cd_vol dl.contDiffAt hd')).mul
    (cd_inv dl.contDiffAt hd' i j)).differentiableAt (by simp))
  have base : M 0 = Y := funext fun _ => by simp [M]
  have hC : (curvaturePolynomial G T W).slope=v := reduce G T W
    (fun _ _ _ => by simp [G,ofDifferentiable,base,L]) (fun _ _ _ => by simp [T,ofDifferentiable,base,L])
    (fun _ _ => by simp [W,ofDifferentiable,L])
    (fun k i j => by
      change deriv (fun r => gamma (L r) (M r) k i j) 0 = deriv (fun r => gamma (L r) (M r) k j i) 0
      rw [funext fun r => gamma_symmetric (L r) (M r) k i j])
    (fun k i j h => (K_tangent_zero_slot X H Y DY k i j h hd).deriv)
  have h := (curvaturePolynomial G T W).tangent.div_const κ
  rw [hC] at h
  exact h

theorem shear_curvature_tangent (κ w b d db : ℝ) (H : V) (DY : Axis → V) :
    HasDerivAt (fun r : ℝ => curvature κ (config w b+r • H) (fun a=>spatialJet w d db a+r • DY a))
      (d * K (config w b) DY 0 1 1 / κ) 0 := by
  apply curvature_variation_of_polynomial
  · simp [det_metric]
  intro G T W hg hk hw hs ht
  rw [curvaturePolynomial_slope G T W w d (fun k i j => (hg k i j).trans (gamma_config w b d db k i j))
    (fun k i j => (hk k i j).trans (K_config w b d db k i j)) (fun i j => by simp [hw]) (hs 2 0 2)]
  rw [ht 0 1 1 (by simp [spatialJet])]

end EMKG.Full.Geometry.Shear
