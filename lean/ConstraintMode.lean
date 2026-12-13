import ConstraintGowdy

/-! Spatial analyticity of the Gowdy mode and identification of a
Hamiltonian germ by uniqueness of the common lattice trajectories. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Set Filter Physical
open scoped Matrix Real ContDiff Topology
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {κ e μ T S : ℝ} {f g b : Fields}

private theorem diagPack_analytic {a b c l : Spatial → ℝ} (ha : ContDiff ℝ ω a)
    (hb : ContDiff ℝ ω b) (hc : ContDiff ℝ ω c) (hl : ContDiff ℝ ω l) :
    ContDiff ℝ ω (fun x => Gowdy.diagPack (a x) (b x) (c x) (l x)) := by
  apply packInitial.contDiff.comp
  apply ContDiff.prodMk _ (hl.prodMk contDiff_const)
  apply contDiff_pi.mpr; intro i; apply contDiff_pi.mpr; intro j
  fin_cases i <;> fin_cases j <;> first | exact ha | exact hb | exact hc | exact contDiff_const

theorem mode_analytic_trace (hk : κ ≠ 0) (p q C : ℝ) :
    AnalyticTrace (Gowdy.modeProfile κ p q C).fields := by
  let d := Gowdy.modeProfile κ p q C
  have K := Gowdy.modeProfile_initial κ p q C
  have F : ContDiff ℝ ω (fun x : Spatial => d.φ (0,x)) := by
    rw [show (fun x : Spatial => d.φ (0,x)) = fun x => p*Real.cos (x 0)
      from funext fun x => (K x).1]
    fun_prop
  have P : ContDiff ℝ ω (fun x : Spatial => Gowdy.dt d.φ (0,x)) := by
    rw [show (fun x : Spatial => Gowdy.dt d.φ (0,x)) = fun x => q*Real.cos (x 0)
      from funext fun x => (K x).2.1]
    fun_prop
  have D : ContDiff ℝ ω (fun x : Spatial => Gowdy.dx d.φ (0,x)) := by
    rw [show (fun x : Spatial => Gowdy.dx d.φ (0,x)) = fun x => -p*Real.sin (x 0)
      from funext (Gowdy.mode_initial_gradient κ p q C)]
    fun_prop
  have U : ContDiff ℝ ω (fun x : Spatial => d.u (0,x)) := by
    rw [show (fun x : Spatial => d.u (0,x)) =
        fun x => C+(κ/4)*p*q*(Real.cos (x 0))^2 from funext fun x => (K x).2.2]
    fun_prop
  have R : ContDiff ℝ ω (fun x : Spatial => Gowdy.rad (0,x)) := contDiff_const (c:=Real.exp 0)
  have V : ContDiff ℝ ω (fun x : Spatial => Gowdy.dt d.u (0,x)) := by
    simp_rw [d.timeU]
    exact contDiff_const.add (contDiff_const.mul
      ((P.pow 2).add ((R.pow 2).mul (D.pow 2))))
  have M : ContDiff ℝ ω (fun x : Spatial => d.m (0,x)) := U.exp
  have L : ContDiff ℝ ω (fun x : Spatial => -1/(κ*(d.m (0,x))^2)) :=
    contDiff_const.div (contDiff_const.mul (M.pow 2))
      (fun _ => mul_ne_zero hk (pow_ne_zero _ (Real.exp_pos _).ne'))
  have B : ContDiff ℝ ω (fun x : Spatial => -(Gowdy.dt d.u (0,x)+1/2)/(κ*Gowdy.rad (0,x))) :=
    (V.add contDiff_const).neg.div (contDiff_const.mul R)
      (fun _ => mul_ne_zero hk (Real.exp_pos _).ne')
  have H : ContDiff ℝ ω (fun x : Spatial => fieldValue d.fields (0,x)) :=
    ((diagPack_analytic (M.pow 2) R R (M.mul R)).prodMk
      (diagPack_analytic L B B contDiff_const)).prodMk
      (((contDiff_const (c:=(0 : Spatial))).prodMk (F.prodMk (contDiff_const (c:=(0:ℝ))))).prodMk
       ((contDiff_const (c:=(0 : Spatial))).prodMk (P.prodMk (contDiff_const (c:=(0:ℝ))))))
  exact fun _ _ => H.contDiffAt.analyticAt

/-- Two uniform canonical phase limits with the same initial trace agree,
even when the comparison regions and the constants differ. -/
theorem phase_unique {U V : Region} (pf : PeriodicOn (Icc 0 T) (fieldValue f))
    (pg : PeriodicOn (Icc 0 T) (fieldValue g))
    (eq : SliceEq f g) (hf : PhaseConclusion U κ e μ T f)
    (hg : PhaseConclusion V κ e μ T g) :
    ∀ t ∈ Icc 0 T, ∀ x : Spatial, fieldValue f (t,x) = fieldValue g (t,x) := by
  obtain ⟨_,_,u,_,_,Hu,_,_,Fu⟩ := hf
  obtain ⟨_,_,v,_,_,Hv,_,_,Fv⟩ := hg
  intro t ht x
  obtain ⟨y,hy,hxy⟩ := periodic_representative x
  rw [pf t ht x y hxy,pg t ht x y hxy]
  have E : (fun n => phaseAt n (u n) (t,y)) =ᶠ[atTop]
      (fun n => phaseAt n (v n) (t,y)) := by
    filter_upwards [Hu,Hv] with n A B
    have I : u n 0 = samplePhase g n 0 := A.1.initial.trans (eq.samples n)
    have J := B.1.unique (u n) I A.1.canonical ht
    simp only [phaseAt,J]
  have m : (t,y) ∈ Icc 0 T ×ˢ cube := ⟨ht,hy⟩
  exact tendsto_nhds_unique ((Fu.tendsto_at m).congr' E) (Fv.tendsto_at m)

theorem phase_of_chart (hk : κ ≠ 0) (he : e ≠ 0) (ht : 0 ≤ T)
    (h : SliceDevelopment κ e μ T b f) : ∃ U, PhaseConclusion U κ e μ T f := by
  obtain ⟨_,law,⟨I,ho,hc,hi,hf,hp⟩,S,hs,hv,had,hx⟩ := h
  exact emkg_continuum_limit κ e μ T hk he ht I ho hc hi f hf hp law S hs hv had hx

private theorem periodic_on_chart (h : SliceDevelopment κ e μ T b f) :
    PeriodicOn (Icc 0 T) (fieldValue f) := by
  obtain ⟨_,_,⟨_,_,_,hi,_,hp⟩,_⟩ := h
  intro t ht x y hxy
  have H := hi ht
  simp only [fieldValue,hp.X t H x y hxy,hp.P t H x y hxy,fun i => hp.A i t H x y hxy,
    hp.φ t H x y hxy,fun i => hp.E i t H x y hxy,hp.p t H x y hxy]

theorem chart_unique (hk : κ ≠ 0) (he : e ≠ 0) (ht : 0 ≤ T)
    (hf : SliceDevelopment κ e μ T b f) (hg : SliceDevelopment κ e μ T b g) :
    ∀ t ∈ Icc 0 T, ∀ x : Spatial, fieldValue f (t,x) = fieldValue g (t,x) := by
  obtain ⟨_,F⟩ := phase_of_chart hk he ht hf
  obtain ⟨_,G⟩ := phase_of_chart hk he ht hg
  exact phase_unique (periodic_on_chart hf) (periodic_on_chart hg) (fun x => (hf.1 x).trans (hg.1 x).symm) F G

private theorem chart_near_trace (ht : 0 < T) (hf : RegularFields f) (pf : PeriodicFields f)
    (eq : SliceEq f b) (law : VariationalLaw κ e μ T f)
    {A : Set V} (ho : IsOpen A) (hc : Convex ℝ A) (had : A ⊆ admissibleConfigs)
    (cover : ∀ x ∈ cube, b.X (0,x) ∈ A) :
    ∃ r > 0, ∀ τ ≤ r, SliceDevelopment κ e μ τ b f := by
  have incl : ({0} : Set ℝ) ×ˢ cube ⊆ f.X ⁻¹' A := by
    rintro ⟨t,x⟩ ⟨(rfl : t=0),hx⟩
    have H : f.X (0,x) = b.X (0,x) := congrArg (fun u => u.1.1) (eq x)
    change f.X (0,x) ∈ A
    rw [H]
    exact cover x hx
  obtain ⟨I,U,hI,_,hi,hu,inc⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc
    (ho.preimage hf.X.continuous) incl
  have H := hI.mem_nhds (singleton_subset_iff.mp hi)
  obtain ⟨r,hr,hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp (mem_nhdsWithin_of_mem_nhds H)
  have reg : SlabRegular univ f :=
    ⟨fun _ _ => hf.X.contDiffAt,fun _ _ => hf.P.contDiffAt,fun i _ _ => (hf.A i).contDiffAt,
     fun _ _ => hf.φ.contDiffAt,fun i _ _ => (hf.E i).contDiffAt,fun _ _ => hf.p.contDiffAt,
     fun z _ => hf.det z,fun z _ => hf.lapse z⟩
  have per : SlabPeriodic univ f :=
    ⟨fun t _ => pf.X t,fun t _ => pf.P t,fun i t _ => pf.A i t,fun t _ => pf.φ t,
     fun i t _ => pf.E i t,fun t _ => pf.p t⟩
  refine ⟨min T r,lt_min ht hr,fun τ hτ =>
    ⟨eq,fun t h => law t ⟨h.1,h.2.trans (hτ.trans (min_le_left _ _))⟩,
    ⟨univ,isOpen_univ,convex_univ,subset_univ _,reg,per⟩,A,ho,hc,fun _ h => had h,?_⟩⟩
  exact fun _ h _ hx => inc ⟨hsub ⟨h.1,h.2.trans (hτ.trans (min_le_right _ _))⟩,hu hx⟩

/-- Smooth canonical uniqueness near a common initial trace follows by
comparing the same finite-dimensional initial value problems. No analytic
assumption, matter normalization or constraint is used here. -/
theorem smooth_germ_unique (hk : κ ≠ 0) (he : e ≠ 0) (ht : 0 < T) (hs : 0 < S)
    (hf : RegularFields f) (hg : RegularFields g) (pf : PeriodicFields f) (pg : PeriodicFields g)
    (eq : SliceEq f g) (F : VariationalLaw κ e μ T f) (G : VariationalLaw κ e μ S g)
    {A : Set V} (ho : IsOpen A) (hc : Convex ℝ A) (had : A ⊆ admissibleConfigs)
    (cover : ∀ x ∈ cube, g.X (0,x) ∈ A) :
    ∃ τ > 0, τ ≤ min T S ∧ ∀ t ∈ Icc 0 τ, ∀ x : Spatial,
      fieldValue f (t,x) = fieldValue g (t,x) := by
  obtain ⟨u,hu,P⟩ := chart_near_trace ht hf pf eq F ho hc had cover
  obtain ⟨v,hv,Q⟩ := chart_near_trace hs hg pg (fun _ => rfl) G ho hc had cover
  let τ := min (min T S) (min u v)
  have t : 0 < τ := lt_min (lt_min ht hs) (lt_min hu hv)
  have k : τ ≤ min u v := min_le_right _ _
  exact ⟨τ,t,min_le_left _ _,chart_unique hk he t.le
    (P τ (k.trans (min_le_left _ _))) (Q τ (k.trans (min_le_right _ _)))⟩

/-- Use ordinary initial samples. They already satisfy discrete Gauss
before evolution, even when the scalar has zeros. -/
theorem gowdy_sample_of_chart (d : Gowdy.Profile κ) (hk : κ ≠ 0) (he : e ≠ 0)
    (ht : 0 ≤ T) (h : SliceDevelopment κ e 0 T d.fields f) :
    ∃ U, Gowdy.SampledConclusion U κ e T f := by
  obtain ⟨U,C,D,u,hC,hD,sol,lim,jet,phase⟩ := phase_of_chart hk he ht h
  refine ⟨U,C,D,u,hC,hD,?_,lim,jet,phase⟩
  filter_upwards [sol] with n hn
  refine ⟨hn.1,?_,hn.2⟩
  intro t h' x
  rw [(hn.1.conserved t h').1 x,hn.1.initial,h.1.samples n]
  exact d.sample_gauss e 0 n x

theorem gowdy_germ (d : Gowdy.Profile κ) (hk : κ ≠ 0) (he : e ≠ 0)
    (a : AnalyticTrace d.fields) :
    ∃ (g : Fields) (T : ℝ), 0<T ∧ RegularFields g ∧ PeriodicFields g ∧ SliceEq g d.fields ∧
      (∀ x ∈ cube, AnalyticAt ℝ (fieldValue g) (0,x)) ∧ VariationalLaw κ e 0 T g ∧
      (∃ U : Region, Gowdy.SampledConclusion U κ e T g) ∧
      ∀ t ∈ Icc 0 T, ∀ x : Spatial, fieldValue g (t,x) = fieldValue d.fields (t,x) := by
  have H := d.regular hk
  have pd (z : SpaceTime) : (q (d.fields.X z)).PosDef :=
    Gowdy.metric_positive _ _ (Real.exp_pos _) (Real.exp_pos _)
  have zero (z : SpaceTime) : shift (d.fields.X z) = 0 := Gowdy.shift_config _ _
  have Ad (x : Spatial) : d.fields.X (0,x) ∈ admissibleConfigs := by
    refine ⟨pd _,H.lapse _,?_⟩
    rw [Timelike,zero,Matrix.mulVec_zero,dotProduct_zero]
    exact sq_pos_of_pos (H.lapse _)
  obtain ⟨g,T,t,r,p,eq,b,L⟩ :=
    (analytic_hamiltonian_iff κ e 0 d.fields H d.periodic Ad).mp a
  obtain ⟨A,ho,hc,had,X⟩ := zeroShift_chart d.fields.X H.X.continuous pd H.lapse zero T
  have cover := X 0 ⟨le_rfl,t.le⟩
  obtain ⟨u,hu,P⟩ := chart_near_trace t r p eq L ho hc had cover
  obtain ⟨v,hv,Q⟩ := chart_near_trace t H d.periodic (fun _ => rfl)
    (d.variational_law hk e T) ho hc had cover
  have j := lt_min hu hv
  have F := P _ (min_le_left u v)
  have G := Q _ (min_le_right u v)
  exact ⟨g,min u v,j,r,p,eq,b,F.2.1,gowdy_sample_of_chart d hk he j.le F,
    chart_unique hk he j.le F G⟩

theorem gowdy_mode_germ (hk : κ ≠ 0) (he : e ≠ 0) (p q C : ℝ) :
    let d := Gowdy.modeProfile κ p q C
    ∃ (g : Fields) (T : ℝ), 0<T ∧ RegularFields g ∧ PeriodicFields g ∧ SliceEq g d.fields ∧
      (∀ x ∈ cube, AnalyticAt ℝ (fieldValue g) (0,x)) ∧ VariationalLaw κ e 0 T g ∧
      (∃ U : Region, Gowdy.SampledConclusion U κ e T g) ∧
      ∀ t ∈ Icc 0 T, ∀ x : Spatial, fieldValue g (t,x) = fieldValue d.fields (t,x) :=
  gowdy_germ _ hk he (mode_analytic_trace hk p q C)

#print axioms smooth_germ_unique
#print axioms gowdy_mode_germ
end EMKG.Full.Geometry.Charged.Jets
