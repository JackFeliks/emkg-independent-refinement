import EulerLaw

/-! Continuum first variation before integrating over space. The two
auxiliary observations vanish on every field variation. The curl pairing
uses all ordered pairs, so its boundary term uses the antisymmetric part
of the covector with no additional factor. -/
noncomputable section
namespace EMKG.Full
open Physical Finset Repair.Midpoint Repair.Midpoint.Gauge
open scoped RealInnerProductSpace ContDiff
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 160000

def fieldValue (u : Fields) (z : SpaceTime) : CanonicalPoint :=
  ((u.X z,u.P z), (fun i => u.A i z,u.φ z), (fun i => u.E i z,u.p z))

def pointOmega (a b : CanonicalPoint) : ℝ :=
  (⟪a.1.1,b.1.2⟫ - ⟪a.1.2,b.1.1⟫) +
    ((∑ i, a.2.1.1 i * b.2.2.1 i) - (∑ i, a.2.2.1 i * b.2.1.1 i) +
      (dot a.2.1.2 b.2.2.2 - dot a.2.2.2 b.2.1.2))

theorem omega_fromSites {G : Type} [Fintype G] (a b : G → CanonicalPoint) :
    omega (fromSites a) (fromSites b) = ∑ x, pointOmega (a x) (b x) := by
  simp only [omega, fromSites, pairing, pointOmega, sum_add_distrib, sum_sub_distrib]
  rw [sum_comm (f := fun i x => (a x).2.1.1 i * (b x).2.2.1 i),
    sum_comm (f := fun i x => (a x).2.2.1 i * (b x).2.1.1 i)]

def current (g : SpaceTime → OJet) (u : Fields) (i : Axis) (z : SpaceTime) : ℝ :=
  ⟪(g z).1.2.2.1 i,u.X z⟫ + dot ((g z).2.2.2.1.2 i) (u.φ z) +
    ∑ j, ((g z).2.2.2.2 i j - (g z).2.2.2.2 j i) * u.A j z

theorem current_periodic {g : SpaceTime → OJet} (hp : FieldPeriodic g) (u : Fields)
    (hX : FieldPeriodic u.X) (hφ : FieldPeriodic u.φ)
    (hA : ∀ i, FieldPeriodic (u.A i)) (i : Axis) : FieldPeriodic (current g u i) := by
  intro t x y hxy
  simp only [current, hp t x y hxy, hX t x y hxy, hφ t x y hxy,
    fun j => hA j t x y hxy]

theorem current_smooth {g : SpaceTime → OJet} (hg : ContDiff ℝ ∞ g) (u : Fields)
    (hX : ContDiff ℝ ∞ u.X) (hφ : ContDiff ℝ ∞ u.φ)
    (hA : ∀ i, ContDiff ℝ ∞ (u.A i)) (i : Axis) : ContDiff ℝ ∞ (current g u i) := by
  have Y := contDiff_pi.mp hg.fst.snd.snd.fst i
  have D := contDiff_pi.mp hg.snd.snd.snd.fst.snd i
  have B (j k : Axis) := contDiff_pi.mp (contDiff_pi.mp hg.snd.snd.snd.snd j) k
  unfold current
  exact ((Y.inner ℝ hX).add ((D.fst.mul hφ.fst).add (D.snd.mul hφ.snd))).add
    (ContDiff.sum fun j _ => ((B i j).sub (B j i)).mul (hA j))

private theorem axis_derivative {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : SpaceTime → F} (hf : ContDiff ℝ ∞ f) (z : SpaceTime) (i : Axis) :
    HasDerivAt (fun t : ℝ => f (z + t • direction i)) (spatialD f z i) 0 := by
  have h : HasDerivAt (fun t : ℝ => z + t • direction i) (direction i) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (direction i)).const_add z
  exact (hf.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt_of_eq 0 h (by simp)

private theorem plane_rule {p q : ℝ → Plane} {a b : Plane}
    (hp : HasDerivAt p a 0) (hq : HasDerivAt q b 0) :
    HasDerivAt (fun t => dot (p t) (q t)) (dot a (q 0) + dot (p 0) b) 0 := by
  have p₁ : HasDerivAt (fun t => (p t).1) a.1 0 := hp.fst
  have p₂ : HasDerivAt (fun t => (p t).2) a.2 0 := hp.snd
  have q₁ : HasDerivAt (fun t => (q t).1) b.1 0 := hq.fst
  have q₂ : HasDerivAt (fun t => (q t).2) b.2 0 := hq.snd
  apply ((p₁.fun_mul q₁).fun_add (p₂.fun_mul q₂)).congr_deriv
  unfold dot
  ring

theorem current_derivative {g : SpaceTime → OJet} (hg : ContDiff ℝ ∞ g) (u : Fields)
    (hX : ContDiff ℝ ∞ u.X) (hφ : ContDiff ℝ ∞ u.φ)
    (hA : ∀ i, ContDiff ℝ ∞ (u.A i)) (z : SpaceTime) (i : Axis) :
    spatialD (current g u i) z i =
      (⟪(g z).1.2.2.1 i,spatialD u.X z i⟫ + ⟪(spatialD g z i).1.2.2.1 i,u.X z⟫) +
      (dot ((spatialD g z i).2.2.2.1.2 i) (u.φ z) +
        dot ((g z).2.2.2.1.2 i) (spatialD u.φ z i)) +
      ∑ j, (((spatialD g z i).2.2.2.2 i j - (spatialD g z i).2.2.2.2 j i) * u.A j z +
        ((g z).2.2.2.2 i j - (g z).2.2.2.2 j i) * spatialD (u.A j) z i) := by
  have h := axis_derivative hg z i
  have Y := hasDerivAt_pi.mp h.fst.snd.snd.fst i
  have D := hasDerivAt_pi.mp h.snd.snd.snd.fst.snd i
  have B (j k : Axis) := hasDerivAt_pi.mp (hasDerivAt_pi.mp h.snd.snd.snd.snd j) k
  have a := Y.inner ℝ (axis_derivative hX z i)
  have b := plane_rule D (axis_derivative hφ z i)
  have c (j : Axis) (_ : j ∈ (univ : Finset Axis)) :=
    ((B i j).fun_sub (B j i)).fun_mul (axis_derivative (hA j) z i)
  have H := axis_derivative (current_smooth hg u hX hφ hA i) z i
  simpa only [zero_smul, add_zero] using H.unique
    ((a.fun_add b).fun_add (HasDerivAt.fun_sum c))


private theorem curl_terms (B d : Axis → Axis → ℝ) :
    (∑ i, ∑ j, B i j * (d i j - d j i)) =
      ∑ i, ∑ j, (B i j - B j i) * d i j := by
  simp only [mul_sub, sub_mul, sum_sub_distrib]
  rw [sum_comm (f := fun i j => B i j * d j i)]

private theorem plane_div (p q : Plane) (d : Axis → Plane) :
    dot (-(p - ∑ i, d i)) q = -dot p q + ∑ i, dot (d i) q := by
  simp only [dot, Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub, Prod.fst_sum,
    Prod.snd_sum, sum_mul, sum_add_distrib, neg_mul, sub_mul]
  ring

private theorem edge_div (a b : ℝ) (d : Axis → ℝ) :
    -(a - ∑ i, d i) * b = -(a * b) + ∑ i, d i * b := by
  rw [← sum_mul]
  ring

private theorem plane_zero_right (p : Plane) : dot p 0 = 0 := by simp [dot]

/-- The first variation splits into the canonical pairing with the
Euler field and a divergence. Only the differentiated test fields
need regularity. Their values obey no metric or lapse restrictions. -/
theorem euler_work {g : SpaceTime → OJet} (hg : ContDiff ℝ ∞ g) (u : Fields)
    (hX : ContDiff ℝ ∞ u.X) (hφ : ContDiff ℝ ∞ u.φ)
    (hA : ∀ i, ContDiff ℝ ∞ (u.A i)) (z : SpaceTime) :
    odot (g z) (fieldJet u z) = pointOmega (euler g z) (fieldValue u z) +
      ∑ i, spatialD (current g u i) z i := by
  simp only [odot, fieldJet, Pi.zero_apply, inner_zero_right, plane_zero_right, sum_const_zero,
    pointOmega, euler, fieldValue, current_derivative hg u hX hφ hA, inner_neg_left,
    inner_sub_left, sum_inner, plane_div, edge_div, sum_add_distrib, sum_neg_distrib]
  rw [curl_terms (g z).2.2.2.2 (fun i j => spatialD (u.A j) z i),
    sum_comm (f := fun j i =>
      ((spatialD g z i).2.2.2.2 i j - (spatialD g z i).2.2.2.2 j i) * u.A j z)]
  ring

/-- The coincident scalar copies contribute to the vertex variation
through the transpose of the identification map. The current is unchanged. -/
theorem identified_euler_work {g : SpaceTime → OJet} (hg : ContDiff ℝ ∞ g) (u : Fields)
    (hX : ContDiff ℝ ∞ u.X) (hφ : ContDiff ℝ ∞ u.φ)
    (hA : ∀ i, ContDiff ℝ ∞ (u.A i)) (z : SpaceTime) :
    odot (g z) (identify (fieldJet u z)) =
      pointOmega (euler (fun y => identifyT (g y)) z) (fieldValue u z) +
        ∑ i, spatialD (current g u i) z i := by
  rw [← identify_adjoint]
  have hs : ContDiff ℝ ∞ (fun y => identifyT (g y)) := identifyT.contDiff.comp hg
  exact euler_work hs u hX hφ hA z

/-- At a zero of the test variation only the divergence contributes. -/
theorem euler_work_zero_value {g : SpaceTime → OJet} (hg : ContDiff ℝ ∞ g) (u : Fields)
    (hX : ContDiff ℝ ∞ u.X) (hφ : ContDiff ℝ ∞ u.φ)
    (hA : ∀ i, ContDiff ℝ ∞ (u.A i)) (z : SpaceTime) (hv : fieldValue u z = 0) :
    odot (g z) (fieldJet u z) = ∑ i, spatialD (current g u i) z i := by
  rw [euler_work hg u hX hφ hA, hv]
  simp [pointOmega, dot]

/-- Without derivative covectors there is no boundary term. Symmetric
curl covectors and both auxiliary slots may be arbitrary. -/
theorem euler_work_no_flux {g : SpaceTime → OJet} (hg : ContDiff ℝ ∞ g) (u : Fields)
    (hX : ContDiff ℝ ∞ u.X) (hφ : ContDiff ℝ ∞ u.φ)
    (hA : ∀ i, ContDiff ℝ ∞ (u.A i))
    (hY : ∀ z i, (g z).1.2.2.1 i = 0) (hD : ∀ z i, (g z).2.2.2.1.2 i = 0)
    (hB : ∀ z i j, (g z).2.2.2.2 i j = (g z).2.2.2.2 j i) (z : SpaceTime) :
    odot (g z) (fieldJet u z) = pointOmega (euler g z) (fieldValue u z) := by
  have hc (i : Axis) : current g u i = fun _ => 0 := by
    funext y
    have hz (j : Axis) : (g y).2.2.2.2 i j - (g y).2.2.2.2 j i = 0 :=
      sub_eq_zero.mpr (hB y i j)
    simp [current, hY, hD, hz, dot]
  rw [euler_work hg u hX hφ hA]
  simp [hc, spatialD]

#print axioms identified_euler_work
#print axioms euler_work_zero_value
#print axioms euler_work_no_flux
#print axioms omega_fromSites
#print axioms current_periodic
#print axioms current_smooth
#print axioms current_derivative
#print axioms euler_work
end EMKG.Full
