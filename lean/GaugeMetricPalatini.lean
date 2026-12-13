import GaugeMetricRicciIntegral

/-! Spatial derivatives commute with metric line differentiation.
The resulting Palatini identity retains every connection term. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open Set Filter Metric
open scoped Real Topology Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {X W : SpaceTime → V} {s v : Scalar} {f : Fields} {κ : ℝ}

theorem parameter_spatial {F : ℝ → Scalar} {z : SpaceTime}
    (h : ContDiffAt ℝ ∞ (fun w : ℝ × SpaceTime => F w.1 w.2) (0,z)) (i : Axis) :
    HasDerivAt (fun r : ℝ => spatialD (F r) z i)
      (spatialD (fun p => deriv (fun r => F r p) 0) z i) 0 := by
  let G (p : ℝ × SpaceTime) := F p.1 p.2
  let T : ℝ × SpaceTime := (1,0)
  let A : ℝ × SpaceTime := (0,direction i)
  have H : ContDiffAt ℝ 2 G (0,z) := contDiffAt_infty.mp h 2
  have N : ∀ᶠ p in 𝓝 ((0:ℝ),z), DifferentiableAt ℝ G p :=
    (H.eventually (by norm_num)).mono fun _ m => m.differentiableAt (by simp)
  have D := (h.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)
  have J (a b : ℝ × SpaceTime) : HasDerivAt
      (fun r : ℝ => fderiv ℝ G (((0:ℝ),z) + r • b) a)
      (fderiv ℝ (fderiv ℝ G) (0,z) b a) 0 := by
    let L : ((ℝ × SpaceTime) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ a
    have line : HasDerivAt (fun r : ℝ => ((0:ℝ),z)+r • b) b 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const b).const_add ((0:ℝ),z)
    exact (L.hasFDerivAt.comp (0,z) D.hasFDerivAt).comp_hasDerivAt_of_eq 0
      line (by simp)
  have E : (fun p => deriv (fun r => F r p) 0) =ᶠ[𝓝 z]
      fun p => fderiv ℝ G (0,p) T := by
    have L : Tendsto (fun p : SpaceTime => ((0:ℝ),p)) (𝓝 z) (𝓝 (0,z)) :=
      continuousAt_const.prodMk continuousAt_id
    filter_upwards [L.eventually N] with p hp
    have U := homogeneous_line_change G (0,p) T hp
    simpa [G,T] using U.deriv
  have B : spatialD (fun p => deriv (fun r => F r p) 0) z i =
      fderiv ℝ (fderiv ℝ G) (0,z) A T := by
    rw [spatialD,E.fderiv_eq]
    let L (p : SpaceTime) := fderiv ℝ G (0,p) T
    have Ld : DifferentiableAt ℝ L z :=
      (D.comp (f:=fun p : SpaceTime => ((0:ℝ),p)) z
        ((differentiableAt_const (0:ℝ)).prodMk differentiableAt_id)).clm_apply
          (differentiableAt_const T)
    apply (homogeneous_line_change L z (direction i) Ld).unique
    simpa [A,L] using J T A
  rw [B,(H.isSymmSndFDerivAt (by norm_num [minSmoothness])).eq A T]
  apply (J A T).congr_of_eventuallyEq
  have L : Tendsto (fun r : ℝ => (r,z)) (𝓝 0) (𝓝 (0,z)) :=
    continuousAt_id.prodMk continuousAt_const
  filter_upwards [L.eventually N] with r hr
  have d : DifferentiableAt ℝ (F r) z :=
    hr.comp (f:=fun p : SpaceTime => (r,p)) z
      ((differentiableAt_const r).prodMk differentiableAt_id)
  have C : ((0:ℝ),z) + r • T = (r,z) := by simp [T]
  rw [C]
  apply (homogeneous_line_change (F r) z (direction i) d).unique
  simpa [G,A] using homogeneous_line_change G (r,z) A hr

def connLinear (X W : SpaceTime → V) : SpatialConnection := fun k i j z =>
  ∑ a, inv (X z) k a * ((q (spatialD W z i) j a + q (spatialD W z j) i a -
    q (spatialD W z a) i j)/2 - ∑ b, q (W z) a b * spatialLeviCivita X b i j z)

def connTrace (X : SpaceTime → V) (D : SpatialConnection) (a : Axis) (z : SpaceTime) :=
  ∑ i, ∑ j, (inv (X z) i j * D a i j z - inv (X z) i a * D j i j z)

def connectionSlope (X W : SpaceTime → V) : SpatialConnection := fun k i j z =>
  deriv (fun r : ℝ => spatialLeviCivita (X+r • W) k i j z) 0

def palatini (G D : SpatialConnection) (i j : Axis) (z : SpaceTime) :=
  ∑ k, (spatialD (D k i j) z k - spatialD (D k i k) z j +
    ∑ l, (D k k l z * G l i j z + G k k l z * D l i j z -
      (D k j l z * G l i k z + G k j l z * D l i k z)))

theorem ricci_palatini (hX : ContDiff ℝ ∞ X) (hW : ContDiff ℝ ∞ W) (z : SpaceTime)
    (hd : 0 < (q (X z)).det) (i j : Axis) :
    ricciSlope X W i j z =
      palatini (spatialLeviCivita X) (connectionSlope X W) i j z := by
  let G (k a b : Axis) (r : ℝ) := spatialLeviCivita (X+r • W) k a b
  have C := metric_line_connection_smooth hX hW z hd
  have U : DifferentiableAt ℝ (fun r : ℝ => (r,z)) 0 :=
    differentiableAt_id.prodMk (differentiableAt_const z)
  have D (k a b) : HasDerivAt (fun r : ℝ => G k a b r z)
      (connectionSlope X W k a b z) 0 :=
    (((C k a b).differentiableAt (by simp)).comp
      (f:=fun r : ℝ => (r,z)) (0:ℝ) U).hasDerivAt
  have A (k a b c) : HasDerivAt (fun r : ℝ => spatialD (G k a b r) z c)
      (spatialD (connectionSlope X W k a b) z c) 0 :=
    parameter_spatial (F:=G k a b) (C k a b) c
  have H := HasDerivAt.fun_sum (u:=Finset.univ) fun k _ =>
    ((A k i j k).fun_sub (A k i k j)).fun_add (HasDerivAt.fun_sum
      (u:=Finset.univ) fun l _ =>
        ((D k k l).fun_mul (D l i j)).fun_sub ((D k j l).fun_mul (D l i k)))
  simpa only [ricciSlope,palatini,spatialRicci,ricciProduct,G,zero_smul,add_zero] using H.deriv

#print axioms parameter_spatial
#print axioms ricci_palatini
end EMKG.Full.Geometry.Charged.Jets.ADM
