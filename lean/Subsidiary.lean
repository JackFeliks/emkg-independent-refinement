import EMKGLimit

/-! Propagation of the four normal Einstein equations in a zero-shift
chart with spatially constant lapse. The spatial metric can depend on
all four coordinates. The input is the mixed divergence identity for a
symmetric contravariant tensor density together with its six spatial
equations. No spatial boundary or integral estimate is required. -/
noncomputable section
namespace EMKG.Full.Geometry.Subsidiary
open Set
open scoped Matrix
abbrev Index := Option Axis
abbrev Field := SpaceTime → ℝ
abbrev Tensor := Index → Index → Field

/-- Coordinate coordDs at fixed values of the other coordinates. -/
def coordD : Index → Field → Field
  | none, f => fun z => deriv (fun s => f (s,z.2)) z.1
  | some i, f => fun z => fderiv ℝ (fun x => f (z.1,x)) z.2 (Pi.single i 1)

/-- The time index is none. -/
def metric (N : ℝ → ℝ) (q : SpaceTime → Matrix Axis Axis ℝ) : Tensor
  | none, none => fun z => -(N z.1)^2
  | some i, some j => fun z => q z i j
  | _, _ => 0

def mixed (g D : Tensor) (a b : Index) : Field :=
  fun z => ∑ c, D a c z * g c b z

/-- The densitized coordinate formula for the contracted conservation
law, with the remaining free index lowered. -/
def divergence (g D : Tensor) (ν : Index) : Field :=
  fun z => (∑ μ, coordD μ (mixed g D μ ν) z) -
    (∑ a, ∑ b, D a b z * coordD ν (g a b) z) / 2

def normalZero (D : Tensor) (t : ℝ) : Prop :=
  ∀ x : Spatial, ∀ b : Index, D none b (t,x) = 0

private theorem fixed_zero {f : ℝ → ℝ} {τ : ℝ}
    (h : ∀ t ∈ Icc 0 τ, HasDerivAt f 0 t) (h0 : f 0 = 0) :
    ∀ t ∈ Icc 0 τ, f t = 0 := by
  intro t ht
  exact (constant_of_has_deriv_right_zero
    (f := f) (a := 0) (b := τ) (fun s hs => (h s hs).continuousAt.continuousWithinAt)
    (fun s hs => (h s (Ico_subset_Icc_self hs)).hasDerivWithinAt) t ht).trans h0

private theorem spatial_coordD_zero (f : Field) (i : Axis) (t : ℝ)
    (hz : ∀ x, f (t,x) = 0) (x : Spatial) : coordD (some i) f (t,x) = 0 := by
  have he : (fun y => f (t,y)) = (fun _ : Spatial => (0:ℝ)) := funext hz
  simp [coordD,he]

private theorem mixed_spatial (N : ℝ → ℝ) (q : SpaceTime → Matrix Axis Axis ℝ)
    (D : Tensor) (a : Index) (i : Axis) (z : SpaceTime) :
    mixed (metric N q) D a (some i) z = ∑ j, D a (some j) z * q z j i := by
  simp [mixed,Fintype.sum_option,metric]

private theorem mixed_temporal (N : ℝ → ℝ) (q : SpaceTime → Matrix Axis Axis ℝ)
    (D : Tensor) (a : Index) (z : SpaceTime) :
    mixed (metric N q) D a none z = D a none z * (-(N z.1)^2) := by
  simp [mixed,Fintype.sum_option,metric]

private theorem spatial_eq (N : ℝ → ℝ) (q : SpaceTime → Matrix Axis Axis ℝ)
    (D : Tensor) (t : ℝ) (x : Spatial) (i : Axis)
    (hS : ∀ y j k, D (some j) (some k) (t,y) = 0)
    (hd : divergence (metric N q) D (some i) (t,x) = 0) :
    deriv (fun s => mixed (metric N q) D none (some i) (s,x)) t = 0 := by
  have S (j : Axis) : coordD (some j) (mixed (metric N q) D (some j) (some i)) (t,x) = 0 := by
    apply spatial_coordD_zero
    intro y
    simp [mixed_spatial,hS]
  simp only [divergence,Fintype.sum_option,S,Finset.sum_const_zero,add_zero] at hd
  simpa [metric,coordD,hS] using hd

private theorem temporal_eq (N : ℝ → ℝ) (q : SpaceTime → Matrix Axis Axis ℝ)
    (D : Tensor) (t : ℝ) (x : Spatial)
    (hS : ∀ y j k, D (some j) (some k) (t,y) = 0)
    (hM : ∀ y j, D (some j) none (t,y) = 0)
    (hd : divergence (metric N q) D none (t,x) = 0) :
    deriv (fun s => D none none (s,x) * (-(N s)^2)) t =
      D none none (t,x) * deriv (fun s => -(N s)^2) t / 2 := by
  have S (j : Axis) : coordD (some j) (mixed (metric N q) D (some j) none) (t,x) = 0 := by
    apply spatial_coordD_zero
    intro y
    simp [mixed_temporal,hM]
  simpa [divergence,Fintype.sum_option,S,metric,coordD,hS,hM,mixed_temporal,sub_eq_zero] using hd

/-- The four initial normal equations propagate from the six spatial
equations and covariant conservation. In a block-diagonal nondegenerate
metric, the vanishing time row is equivalent to the vanishing normal
projections. Spatial dependence of q is unrestricted. -/
theorem normal_propagation (N : ℝ → ℝ) (q : SpaceTime → Matrix Axis Axis ℝ)
    (D : Tensor) (τ : ℝ) (hN : Differentiable ℝ N)
    (hq : ∀ x i j, Differentiable ℝ (fun s => q (s,x) i j))
    (hD : ∀ x a b, Differentiable ℝ (fun s => D a b (s,x)))
    (pos : ∀ t ∈ Icc 0 τ, 0 < N t)
    (nondeg : ∀ t ∈ Icc 0 τ, ∀ x, (q (t,x)).det ≠ 0)
    (sym : ∀ z i, D (some i) none z = D none (some i) z)
    (spatial : ∀ t ∈ Icc 0 τ, ∀ x i j, D (some i) (some j) (t,x) = 0)
    (bianchi : ∀ t ∈ Icc 0 τ, ∀ x b, divergence (metric N q) D b (t,x) = 0)
    (initial : normalZero D 0) :
    ∀ t ∈ Icc 0 τ, normalZero D t := by
  have mom (t : ℝ) (ht : t ∈ Icc 0 τ) (x : Spatial) (i : Axis) :
      mixed (metric N q) D none (some i) (t,x) = 0 := by
    apply fixed_zero (τ := τ) _ _ t ht
    · intro s hs
      have der : DifferentiableAt ℝ (fun r => mixed (metric N q) D none (some i) (r,x)) s := by
        simp_rw [mixed_spatial]
        exact DifferentiableAt.fun_sum fun j _ => (hD x none (some j) s).mul (hq x j i s)
      exact der.hasDerivAt.congr_deriv (spatial_eq N q D s x i (spatial s hs) (bianchi s hs x _))
    · simp [mixed_spatial,initial x]
  have zeroi (t : ℝ) (ht : t ∈ Icc 0 τ) (x : Spatial) (i : Axis) :
      D none (some i) (t,x) = 0 := by
    let M := (q (t,x)).transpose
    let w := fun j => D none (some j) (t,x)
    have h : M *ᵥ w = 0 := by
      funext j
      simpa only [M,w,Matrix.mulVec, dotProduct,Matrix.transpose_apply,mixed_spatial,Pi.zero_apply,
        mul_comm] using mom t ht x j
    have H := Matrix.eq_zero_of_mulVec_eq_zero (M := M)
      (by simpa [M] using nondeg t ht x) h
    exact congrFun H i
  have zero0 (t : ℝ) (ht : t ∈ Icc 0 τ) (x : Spatial) :
      N t * D none none (t,x) = 0 := by
    apply fixed_zero (τ := τ) _ _ t ht
    · intro s hs
      have hd := (hD x none none s).hasDerivAt
      have hn := (hN s).hasDerivAt
      have h := temporal_eq N q D s x (spatial s hs)
        (fun y j => (sym _ j).trans (zeroi s hs y j)) (bianchi s hs x _)
      have d : HasDerivAt (fun r => -(N r)^2) (-(2*N s * deriv N s)) s := by
        simpa only [show (-N^2) = (fun r : ℝ => -(N r)^2) by funext r; rfl, Nat.cast_ofNat,Nat.reduceSub,pow_one] using (hn.pow 2).neg
      rw [(hd.fun_mul d).deriv,d.deriv] at h
      apply (hn.fun_mul hd).congr_deriv
      have n := (pos s hs).ne'
      field_simp at h
      linarith
    · simp [initial x]
  intro t ht x b
  cases b with
  | none => exact (mul_eq_zero.mp (zero0 t ht x)).resolve_left (pos t ht).ne'
  | some i => exact zeroi t ht x i

#print axioms normal_propagation
end EMKG.Full.Geometry.Subsidiary
