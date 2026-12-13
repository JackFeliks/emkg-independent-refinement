import InitialDataLift

/-! Initial lapse and shift velocities from arbitrary primary-momentum variations
of the full continuum Hamiltonian density. The spatial derivatives of the metric,
matter fields, and momenta other than the two primary variables are unrestricted. -/
noncomputable section
namespace EMKG.Full.Geometry
open Physical Matrix
open scoped Matrix ContDiff
set_option maxHeartbeats 1500000

def contractedSpatialGamma (X : V) (Y : Axis → V) (i : Axis) : ℝ :=
  ∑ j, ∑ k, inv X j k * gamma X Y i j k

/-- Vary lapse and shift momenta only. -/
def varyPrimary (J : OJet) (r l : ℝ) (b : Spatial) : OJet :=
  ((J.1.1,J.1.2.1 + r • packInitial ((0:Mat),l,b),J.1.2.2),J.2)

private theorem qvar (P : V) (r l : ℝ) (b : Spatial) :
    q (P + r • packInitial ((0:Mat),l,b)) = q P := by
  have E (W : V) : q (P+r • W) = q P + r • q W := by
    ext i j
    simp [q,add_div,mul_div_assoc]
  rw [E,q_packInitial 0 (by simp)]
  simp

private theorem varying_driver (κ e μ : ℝ) (J : OJet) (r l : ℝ) (b : Spatial) :
    continuumDensity κ e μ (varyPrimary J r l b) = continuumDensity κ e μ J -
      driver κ J.1.1 J.1.2.1 J.1.2.2.1 +
      driver κ J.1.1 (J.1.2.1 + r • packInitial ((0:Mat),l,b)) J.1.2.2.1 := by
  simp only [continuumDensity,varyPrimary,kinetic,transport,tr,mix,qvar]
  ring

private theorem momentum_trace (κ : ℝ) (X : V) (k : Mat) (hd : 0 < (q X).det)
    (hk : k.transpose = k) :
    tr X (initialMomentum κ X k) = (vol X / κ) * (-2 * (shape X k).trace) := by
  change (q X * q (initialMomentum κ X k)).trace = _
  rw [initialMomentum_geometric κ X k hk, admPi_mixed κ X k hd]
  simp [Matrix.trace_smul,Matrix.trace_one,Matrix.trace_sub]
  ring

/-- The primary momenta vanish initially. Their unrestricted first variation gives
the lapse velocity N² tr_q k and shift velocity N² q^{jk} Γⁱ_jk. -/
theorem initial_gauge_variation (κ e μ : ℝ) (J : OJet) (k : Mat)
    (hκ : κ ≠ 0) (hd : 0 < (q J.1.1).det) (hk : k.transpose = k)
    (hP : J.1.2.1 = initialMomentum κ J.1.1 k) (hβ : shift J.1.1 = 0)
    (hN : ∀ i, N (J.1.2.2.1 i) = 0) (l : ℝ) (b : Spatial) :
    HasDerivAt (fun r => continuumDensity κ e μ (varyPrimary J r l b))
      (l * (N J.1.1 ^ 2 * (shape J.1.1 k).trace) +
        ∑ i, b i * (N J.1.1 ^ 2 * contractedSpatialGamma J.1.1 J.1.2.2.1 i)) 0 := by
  let X := J.1.1
  let P := J.1.2.1
  let Y := J.1.2.2.1
  let W := packInitial ((0:Mat),l,b)
  have n0 : N P = 0 := by change N J.1.2.1 = 0; rw [hP]; rfl
  have s0 : shift P = 0 := by change shift J.1.2.1 = 0; rw [hP,initialMomentum,shift_packInitial]
  have nv (r : ℝ) : N (P + r • W) = r*l := by
    change N P + r*N W = _
    rw [n0,show N W = l from rfl,zero_add]
  have sv (r : ℝ) (i : Axis) : shift (P + r • W) i = r*b i := by
    change shift P i + r*shift W i = _
    rw [s0,show shift W = b from shift_packInitial _ _ _]; simp
  have tv (r : ℝ) : tr X (P+r • W) = tr X P := by simp only [W,tr,mix,qvar]
  have coeff : -(κ * N X^2 / (2*vol X) * tr X P) = N X^2 * (shape X k).trace := by
    change -(κ * N X^2 / (2*vol X) * tr X J.1.2.1) = _
    rw [hP,momentum_trace κ X k hd hk]
    have hv : vol X ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
    field_simp
  let C := continuumDensity κ e μ J - driver κ X P Y
  let a := κ*N X^3/(8*vol X)
  let B (i : Axis) := N X^2 * contractedSpatialGamma X Y i
  let L := N X^2 * (shape X k).trace
  let S (i : Axis) := κ*N X^3/(2*vol X)*(∑ j, inv X i j*b j)
  have curve (r : ℝ) : continuumDensity κ e μ (varyPrimary J r l b) =
      C + ((r*l)*(L + a*(r*l)) + ∑ i, (r*b i)*(B i-r*S i)) := by
    rw [varying_driver]
    change C + driver κ X (P+r • W) Y = _
    have hr (i : Axis) : (∑ j, inv X i j * (r*b j)) = r * ∑ j, inv X i j * b j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have beta (i : Axis) : shift X i = 0 := congrFun hβ i
    have dN (i : Axis) : N (Y i) = 0 := hN i
    simp only [driver,nv,sv,tv,beta,dN,mul_zero,zero_mul,Finset.sum_const_zero,
      zero_sub,coeff,zero_add,sub_zero,hr,L,a,B,S,contractedSpatialGamma]
    congr 2
    exact Finset.sum_congr rfl fun _ _ => by ring
  have R := hasDerivAt_id' (0 : ℝ)
  have Ld := (R.mul_const l).fun_mul (((R.mul_const l).const_mul a).const_add L)
  have Sd (i : Axis) := (R.mul_const (b i)).fun_mul ((hasDerivAt_const (0:ℝ) (B i)).sub
    (R.mul_const (S i)))
  rw [funext curve]
  apply ((Ld.fun_add (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => Sd i))).const_add C).congr_deriv
  simp [L,B,X,Y]

theorem initial_shift_variation (κ e μ : ℝ) (J : OJet) (k : Mat)
    (hκ : κ ≠ 0) (hd : 0 < (q J.1.1).det) (hk : k.transpose = k)
    (hP : J.1.2.1 = initialMomentum κ J.1.1 k) (hβ : shift J.1.1 = 0)
    (hN : ∀ i, N (J.1.2.2.1 i) = 0) (i : Axis) :
    HasDerivAt (fun r => continuumDensity κ e μ (varyPrimary J r 0 (Pi.single i 1)))
      (N J.1.1^2 * contractedSpatialGamma J.1.1 J.1.2.2.1 i) 0 := by
  simpa [Pi.single_apply,ite_mul] using
    initial_gauge_variation κ e μ J k hκ hd hk hP hβ hN 0 (Pi.single i 1)

theorem constant_lapse_spatial (X : SpaceTime → V) (hX : ContDiff ℝ ∞ X)
    (t n : ℝ) (hn : ∀ x, N (X (t,x)) = n) (x : Spatial) (a : Axis) :
    N (spatialD X (t,x) a) = 0 := by
  let z : SpaceTime := (t,x)
  let L : V →L[ℝ] ℝ := EuclideanSpace.proj 6
  have line : HasDerivAt (fun r : ℝ => z + r • direction a) (direction a) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (direction a)).const_add z
  have H := L.hasFDerivAt.comp_hasDerivAt 0
    ((hX.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt_of_eq 0 line (by simp))
  have E : (fun r : ℝ => L (X (z + r • direction a))) = (fun _ => n) := by
    funext r
    have loc : z + r • direction a = (t,x+r • Pi.single a 1) := by simp [z,direction]
    rw [loc]
    exact hn _
  change HasDerivAt (fun r : ℝ => L (X (z + r • direction a))) _ 0 at H
  rw [E] at H
  exact H.unique (hasDerivAt_const _ _)

/-- The preceding derivative on an actual smooth initial slice, with geometric
Christoffel symbols computed using spatial derivatives of the metric itself. -/
theorem initial_slice_gauge_variation (κ e μ t n : ℝ) (f : Fields) (hX : ContDiff ℝ ∞ f.X)
    (x : Spatial) (k : Mat) (hκ : κ ≠ 0) (hd : 0 < (q (f.X (t,x))).det) (hk : k.transpose = k)
    (hP : f.P (t,x) = initialMomentum κ (f.X (t,x)) k) (hβ : shift (f.X (t,x)) = 0)
    (hn : ∀ y, N (f.X (t,y)) = n) (l : ℝ) (b : Spatial) :
    HasDerivAt (fun r => continuumDensity κ e μ (varyPrimary (fieldJet f (t,x)) r l b))
      (l * (n^2*(shape (f.X (t,x)) k).trace) +
        ∑ i, b i * (n^2 * ∑ j, ∑ m, inv (f.X (t,x)) j m * spatialLeviCivita f.X i j m (t,x))) 0 := by
  have H := initial_gauge_variation κ e μ (fieldJet f (t,x)) k hκ hd hk hP hβ
    (constant_lapse_spatial f.X hX t n hn x) l b
  simpa only [fieldJet,contractedSpatialGamma,spatialLeviCivita_eq_gamma f.X hX,hn x] using H

/-- With nonvanishing lapse, keeping the initial shift stationary requires
the spatial coordinates to have vanishing contracted connection in that direction. -/
theorem stationary_shift_iff (κ e μ : ℝ) (J : OJet) (k : Mat)
    (hκ : κ ≠ 0) (hd : 0 < (q J.1.1).det) (hk : k.transpose = k)
    (hP : J.1.2.1 = initialMomentum κ J.1.1 k) (hβ : shift J.1.1 = 0)
    (hN : ∀ i, N (J.1.2.2.1 i) = 0) (hl : N J.1.1 ≠ 0) (i : Axis) :
    HasDerivAt (fun r => continuumDensity κ e μ (varyPrimary J r 0 (Pi.single i 1))) 0 0 ↔
      contractedSpatialGamma J.1.1 J.1.2.2.1 i = 0 := by
  have H := initial_shift_variation κ e μ J k hκ hd hk hP hβ hN i
  constructor
  · intro h
    exact (mul_eq_zero.mp (H.unique h)).resolve_left (pow_ne_zero _ hl)
  · intro h
    simpa only [h,mul_zero] using H

end EMKG.Full.Geometry
