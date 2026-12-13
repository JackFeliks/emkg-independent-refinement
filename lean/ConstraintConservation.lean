import ConstraintBase

/-! Conservation of the integrated continuum Hamiltonian. This identity
does not by itself imply pointwise propagation of the ADM constraints. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Set Filter Physical MeasureTheory Repair.Midpoint Repair.Midpoint.Gauge
open scoped RealInnerProductSpace ContDiff Topology
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {κ e μ T : ℝ} {f b : Fields}

/-- A common bound for the time derivative on a compact tube justifies
differentiation under the spatial integral even at the ends of the slab. -/
theorem spatialIntegral_time {u : SpaceTime → ℝ} (hu : ContDiff ℝ ∞ u) (t : ℝ) :
    HasDerivAt (spatialIntegral u) (spatialIntegral (dt u) t) t := by
  let I := Icc (t-1) (t+1)
  have he : I ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have hc : IsCompact cube := isCompact_Icc
  have K : IsCompact (I ×ˢ cube) := isCompact_Icc.prod hc
  obtain ⟨C,B⟩ := K.exists_bound_of_continuousOn (smooth_dt hu).continuous.continuousOn
  have hm : ∀ᵐ x ∂volume.restrict cube, x ∈ cube := ae_restrict_mem hc.measurableSet
  let A := fun s x => u (s,x)
  let R := fun s x => dt u (s,x)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=volume.restrict cube)
    (F:=A) (F':=R) (bound:=fun _ => C) he ?_ (spatialIntegrable hu.continuous t)
    (spatialIntegrable (smooth_dt hu).continuous t).aestronglyMeasurable ?_ ?_ ?_).2
  · exact Eventually.of_forall fun s => (spatialIntegrable hu.continuous s).aestronglyMeasurable
  · exact hm.mono fun x hx s hs => B (s,x) ⟨hs,hx⟩
  · exact continuousOn_const.integrableOn_compact hc
  · exact Eventually.of_forall fun x s _ =>
      (hu.differentiable (by simp) (s,x)).hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_id' s).prodMk (hasDerivAt_const _ _))

theorem spatialIntegral_iterated {u : SpaceTime → ℝ} (hu : ContDiff ℝ ∞ u) (n : ℕ) :
    iteratedDeriv n (spatialIntegral u) = spatialIntegral (D n u) := by
  induction n with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ k ih =>
    rw [iteratedDeriv_succ,ih,D_succ]
    exact funext fun t => (spatialIntegral_time (smooth_D hu k) t).deriv

private theorem gradient_rate {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {u : SpaceTime → W} (hu : ContDiff ℝ ∞ u) (z : SpaceTime) (i : Axis) :
    HasDerivAt (fun r : ℝ => spatialD u (z+r • timeAxis) i) (spatialD (dt u) z i) 0 :=
  (Gowdy.line_derivative (smooth_dx hu i) z timeAxis).congr_deriv (congrFun (dt_dx hu i) z)

/-- The differentiated observation agrees with the full jet of the
velocity test. In particular both spatial derivatives in the curl vary. -/
theorem time_jet_variation (hf : RegularFields f) :
    dt (fieldJet f) = fieldJet (unpack (timeField f)) := by
  funext z
  apply (Gowdy.line_derivative (jet_smooth hf) z timeAxis).unique
  exact ((Gowdy.line_derivative hf.X z timeAxis).prodMk
    ((Gowdy.line_derivative hf.P z timeAxis).prodMk
      ((hasDerivAt_pi.mpr (gradient_rate hf.X z)).prodMk (hasDerivAt_const _ 0)))).prodMk
    (((Gowdy.line_derivative hf.φ z timeAxis).prodMk (Gowdy.line_derivative hf.p z timeAxis)).prodMk
      (((hasDerivAt_pi.mpr fun i => Gowdy.line_derivative (hf.A i) z timeAxis).prodMk
        (hasDerivAt_pi.mpr fun i => Gowdy.line_derivative (hf.E i) z timeAxis)).prodMk
        (((hasDerivAt_const _ 0).prodMk (hasDerivAt_pi.mpr (gradient_rate hf.φ z))).prodMk
          (hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j =>
            (gradient_rate (hf.A j) z i).fun_sub (gradient_rate (hf.A i) z j)))))

theorem density_field_smooth (κ e μ : ℝ) (hf : RegularFields f) :
    ContDiff ℝ ∞ (fun z => continuumDensity κ e μ (fieldJet f z)) :=
  contDiff_iff_contDiffAt.mpr fun z =>
    (continuumDensity_smooth κ e μ f hf z).comp z (jet_smooth hf).contDiffAt

theorem continuumH_time (κ e μ : ℝ) (hf : RegularFields f) (t : ℝ) :
    HasDerivAt (continuumH κ e μ f)
      (spatialIntegral (fun z => odot (continuumFlux κ e μ f z)
        (fieldJet (unpack (timeField f)) z)) t) t := by
  have H := spatialIntegral_time (density_field_smooth κ e μ hf) t
  have E : dt (fun z => continuumDensity κ e μ (fieldJet f z)) =
      fun z => odot (continuumFlux κ e μ f z) (fieldJet (unpack (timeField f)) z) := by
    rw [← time_jet_variation hf]
    funext z
    have D := ((continuumDensity_smooth κ e μ f hf z).differentiableAt
      (by simp)).hasFDerivAt.comp z ((jet_smooth hf).differentiable (by simp) z).hasFDerivAt
    change dt (continuumDensity κ e μ ∘ fieldJet f) z = _
    rw [dt,D.fderiv,ContinuousLinearMap.comp_apply,continuumFlux,represent_pair]
    rfl
  rw [E] at H
  exact H

theorem pointOmega_velocity (v : CanonicalPoint) : pointOmega v v = 0 := by
  unfold pointOmega dot
  rw [real_inner_comm (v.1.1) (v.1.2)]
  have I : ∑ i, v.2.1.1 i * v.2.2.1 i = ∑ i, v.2.2.1 i * v.2.1.1 i :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [I]
  ring

/-- Use the full velocity as an admissible test in the variational law.
No sign condition on the Hamiltonian is needed. -/
theorem continuumH_rate_zero (hf : RegularFields f) (pf : PeriodicFields f)
    (law : VariationalLaw κ e μ T f) (t : ℝ) (ht : t ∈ Icc 0 T) :
    HasDerivAt (continuumH κ e μ f) 0 t := by
  let u := unpack (timeField f)
  have hu : ContDiff ℝ ∞ (fieldValue u) := timeField_smooth f hf
  have pu : PeriodicFields u := unpack_periodic (timeField_periodic f hf pf)
  have H := law t ht u hu pu
  have V := continuum_variation κ e μ f u hf (testJet_continuous u hu) t
  have Z : spatialIntegral (fun z => pointOmega (timeField f z) (fieldValue u z)) t = 0 := by
    simp [u,fieldValue_unpack,pointOmega_velocity,spatialIntegral]
  rw [Z] at H
  simp only [continuumH,spatialIntegral,fieldJet_perturb f u hf hu] at H
  exact (continuumH_time κ e μ hf t).congr_deriv (V.unique H)

theorem continuumH_conserved (hf : RegularFields f) (pf : PeriodicFields f)
    (law : VariationalLaw κ e μ T f) (t : ℝ) (ht : t ∈ Icc 0 T) :
    continuumH κ e μ f t = continuumH κ e μ f 0 := by
  have E := norm_image_sub_le_of_norm_deriv_le_segment' (f:=continuumH κ e μ f)
     (a:=0) (b:=T) (f':=fun _ => (0:ℝ)) (C:=0)
     (fun s hs => (continuumH_rate_zero hf pf law s hs).hasDerivWithinAt)
     (fun _ _ => by simp) t ht
  simpa [sub_eq_zero] using E

theorem continuumH_trace (κ e μ : ℝ) (hf : RegularFields f) (hb : RegularFields b)
    (eq : SliceEq f b) : continuumH κ e μ f 0 = continuumH κ e μ b 0 := by
  have H : Contact 1 (fieldValue f) (fieldValue b) := by
    rintro (_|k) hk x
    · exact eq x
    · omega
  have J := (H.jet hf hb).start
  simp only [continuumH,spatialIntegral,J]

/-- The Hamiltonian has a constant jet on the whole closed slab. At the
two endpoints this uses uniqueness of the derivative within [0,T] and
the existence of the full two-sided derivative of the smooth extension. -/
theorem continuumH_jet (ht : 0 < T) (hf : RegularFields f) (pf : PeriodicFields f)
    (law : VariationalLaw κ e μ T f) (n : ℕ) (t : ℝ) (h : t ∈ Icc 0 T) :
    iteratedDeriv n (continuumH κ e μ f) t =
      if n = 0 then continuumH κ e μ f 0 else 0 := by
  induction n generalizing t with
  | zero => simpa using continuumH_conserved hf pf law t h
  | succ k ih =>
    have H : DifferentiableAt ℝ (iteratedDeriv k (continuumH κ e μ f)) t := by
      unfold continuumH
      rw [spatialIntegral_iterated (density_field_smooth κ e μ hf)]
      exact (spatialIntegral_time (smooth_D (density_field_smooth κ e μ hf) k) t).differentiableAt
    have Z : HasDerivWithinAt (iteratedDeriv k (continuumH κ e μ f)) 0 (Icc 0 T) t :=
      (hasDerivAt_const t (if k = 0 then continuumH κ e μ f 0 else 0)).hasDerivWithinAt.congr_of_mem ih h
    have hd := (uniqueDiffOn_Icc ht).uniqueDiffWithinAt h
    rw [iteratedDeriv_succ,← H.derivWithin hd,Z.derivWithin hd,if_neg (Nat.succ_ne_zero k)]

theorem continuumH_iterated_zero (ht : 0 < T) (hf : RegularFields f) (pf : PeriodicFields f)
    (law : VariationalLaw κ e μ T f) (h0 : continuumH κ e μ f 0 = 0)
    (n : ℕ) (t : ℝ) (h : t ∈ Icc 0 T) :
    iteratedDeriv n (continuumH κ e μ f) t = 0 := by
  rw [continuumH_jet ht hf pf law n t h,h0,ite_self]

theorem spatial_H_zero (d : SpatialData) (hk : κ ≠ 0) (ht : 0 < T)
    (hf : RegularFields f) (pf : PeriodicFields f)
    (eq : SliceEq f (d.fields κ e μ)) (law : VariationalLaw κ e μ T f)
    (n : ℕ) (t : ℝ) (h : t ∈ Icc 0 T) :
    iteratedDeriv n (continuumH κ e μ f) t = 0 :=
  continuumH_iterated_zero ht hf pf law
    ((continuumH_trace κ e μ hf (d.regular κ e μ) eq).trans (d.initial_hamiltonian κ e μ hk 0)) n t h

theorem magnetic_H_zero (d : MagneticData) (hk : κ ≠ 0) (ht : 0 < T)
    (hf : RegularFields f) (pf : PeriodicFields f)
    (eq : SliceEq f (d.fields κ e μ)) (law : VariationalLaw κ e μ T f)
    (n : ℕ) (t : ℝ) (h : t ∈ Icc 0 T) :
    iteratedDeriv n (continuumH κ e μ f) t = 0 :=
  continuumH_iterated_zero ht hf pf law
    ((continuumH_trace κ e μ hf (d.regular κ e μ) eq).trans (d.initial_hamiltonian κ e μ hk 0)) n t h

/-- Concrete nonuniform charged data. The same canonical solution that
realizes the projected limit has zero total Hamiltonian. This includes
all time derivatives under the spatial integral. -/
theorem charged_H_examples :
    ∀ b ∈ ({sineData.fields 1 2 1, magneticExample.fields 1 2 1} : Set Fields),
      ∃ (f : Fields) (T : ℝ), 0 < T ∧ RegularFields f ∧ PeriodicFields f ∧
        SliceEq f b ∧ (∀ x ∈ cube, AnalyticAt ℝ (fieldValue f) (0,x)) ∧
        VariationalLaw 1 2 1 T f ∧ ProjectedLimit 1 2 1 T b f ∧
        ∀ t ∈ Icc 0 T, continuumH 1 2 1 f t = 0 ∧
          ∀ n : ℕ, iteratedDeriv n (continuumH 1 2 1 f) t = 0 ∧
            spatialIntegral (D n (fun z => continuumDensity 1 2 1 (fieldJet f z))) t = 0 := by
  intro b hb
  have B : AnalyticLimit 1 2 1 b := by
    rcases Set.mem_insert_iff.mp hb with (rfl | h)
    · exact two_solutions.1.2
    · rw [show b = magneticExample.fields 1 2 1 from h]
      exact two_solutions.2.2
  obtain ⟨f,T,ht,hf,pf,eq,A,law,P,_⟩ := B.exists_solution
  refine ⟨f,T,ht,hf,pf,eq,A,law,P,?_⟩
  have Z (n : ℕ) (t : ℝ) (h : t ∈ Icc 0 T) : iteratedDeriv n (continuumH 1 2 1 f) t = 0 := by
    rcases Set.mem_insert_iff.mp hb with (rfl | h')
    · exact spatial_H_zero sineData one_ne_zero ht hf pf eq law n t h
    · rw [show b = magneticExample.fields 1 2 1 from h'] at eq
      exact magnetic_H_zero magneticExample one_ne_zero ht hf pf eq law n t h
  intro t h
  refine ⟨by simpa using Z 0 t h,fun n => ⟨Z n t h,?_⟩⟩
  rw [← spatialIntegral_iterated (density_field_smooth 1 2 1 hf)]
  exact Z n t h

#print axioms charged_H_examples
#print axioms continuumH_conserved
#print axioms spatial_H_zero
#print axioms magnetic_H_zero

end EMKG.Full.Geometry.Charged.Jets
