import HyperChain

/-! Exact independent variable equations for X and its auxiliary gradient Y. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Hyper
open Physical Finset Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {κ e μ : ℝ} {X : V}


variable {v : SpaceTime → State} {T : ℝ}

namespace YTransport

def projY (i : Axis) : State →L[ℝ] V :=
  bounded {toFun:=fun s => s.2.1.2 i, map_add':=by intros; rfl, map_smul':=by intros; rfl}

def jetY (i : Axis) : OJet →L[ℝ] V :=
  bounded {toFun:=fun s => s.1.2.2.1 i, map_add':=by intros; rfl, map_smul':=by intros; rfl}

def fieldX (v : SpaceTime → State) (z : SpaceTime) := (v z).1.1
def fieldY (v : SpaceTime → State) (i : Axis) (z : SpaceTime) := (v z).2.1.2 i
def err (v : SpaceTime → State) (i : Axis) (z : SpaceTime) := fieldY v i z - dx (fieldX v) i z
def speedB (v : SpaceTime → State) (i : Axis) (z : SpaceTime) := shift (fieldX v z) i
def vel (κ e μ : ℝ) (v : SpaceTime → State) (z : SpaceTime) := (flux κ e μ (v z)).1.2.1
def velX (κ : ℝ) (s : State) (w : V) := (Xflux κ s w).1.1

theorem smoothX (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (fieldX v) := hv.fst.fst
theorem smoothY (hv : ContDiff ℝ ∞ v) (i : Axis) : ContDiff ℝ ∞ (fieldY v i) :=
  (projY i).contDiff.comp hv
theorem smoothE (hv : ContDiff ℝ ∞ v) (i : Axis) : ContDiff ℝ ∞ (err v i) :=
  (smoothY hv i).sub (smooth_dx (smoothX hv) i)
theorem smoothB (hv : ContDiff ℝ ∞ v) (i : Axis) : ContDiff ℝ ∞ (speedB v i) :=
  (EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 10) ⟨i.val + 7, by omega⟩).contDiff.comp (smoothX hv)

theorem gradX (hv : ContDiff ℝ ∞ v) (z : SpaceTime) (i : Axis) :
    dx (fieldX v) i z = (spatialD v z i).1.1 :=
  congrArg (fun L : SpaceTime →L[ℝ] V => L (direction i))
    (hv.differentiable (by simp) z).hasFDerivAt.fst.fst.fderiv

theorem gradY (hv : ContDiff ℝ ∞ v) (z : SpaceTime) (i j : Axis) :
    dx (fieldY v i) j z = (spatialD v z j).2.1.2 i :=
  congrArg (fun L : SpaceTime →L[ℝ] V => L (direction j))
    ((projY i).hasFDerivAt.comp z (hv.differentiable (by simp) z).hasFDerivAt).fderiv

theorem pushY (e : ℝ) (i : Axis) (j g : OJet) :
    (push e j g 0).2.1.2 i = 0 := by
  have U := (observe_smooth e).differentiable (by simp) j
  have A := (projY i).hasFDerivAt.comp j U.hasFDerivAt
  have H : projY i ∘ observe e = jetY i := rfl
  rw [H] at A
  exact congrArg (fun L : OJet →L[ℝ] V => L (prolongAssemble (g,0)).2)
    (A.unique (jetY i).hasFDerivAt)

theorem pushX (e : ℝ) (j g : OJet) : (push e j g 0).1.1 = g.1.2.1 :=
  congrArg (fun w : CanonicalPoint => w.1.1) (read_push e j (prolongAssemble (g,0)).2)

theorem dtX (hv : ContDiff ℝ ∞ v) (R : RawSystem κ e μ T v)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (x : Spatial) :
    dt (fieldX v) (t,x) = vel κ e μ v (t,x) - ∑ j, speedB v j (t,x) • err v j (t,x) := by
  let z := (t,x)
  have D : dt (fieldX v) (t,x) = (dt v (t,x)).1.1 :=
    congrArg (fun L : SpaceTime →L[ℝ] V => L timeAxis)
      (hv.differentiable (by simp) z).hasFDerivAt.fst.fst.fderiv
  rw [D,R t ht x]
  simp only [rawRHS,rawSource,rawOperator,Prod.fst_add,pushX,vel,err,gradX hv,
    speedB,fieldY,fieldX,smul_sub,sum_sub_distrib]
  abel

theorem dtY (hk : κ ≠ 0) (hv : ContDiff ℝ ∞ v)
    (hq : ∀ z, (q (v z).1.1).PosDef) (hn : ∀ z, 0 < N (v z).1.1)
    (R : RawSystem κ e μ T v) {t : ℝ} (ht : t ∈ Set.Icc 0 T) (x : Spatial) (i : Axis) :
    dt (fieldY v i) (t,x) =
      velX κ (v (t,x)) (fieldY v i (t,x)) +
      (gAction κ (v (t,x)).1.1 (spatialD v (t,x) i).2.1).1 +
      ∑ j, speedB v j (t,x) • (dx (fieldY v i) j (t,x) - dx (fieldY v j) i (t,x)) := by
  let z := (t,x)
  have D : dt (fieldY v i) (t,x) = (dt v (t,x)).2.1.2 i :=
    congrArg (fun L : SpaceTime →L[ℝ] V => L timeAxis)
      ((projY i).hasFDerivAt.comp z (hv.differentiable (by simp) z).hasFDerivAt).fderiv
  have L : (gAction κ (v (t,x)).1.1 (spatialD v (t,x) i).2.1).1 =
      (liftG κ (v (t,x)).1.1 (spatialD v (t,x) i).2.1).1 +
      ∑ j, speedB v j (t,x) • (spatialD v (t,x) i).2.1.2 j :=
    Repair.JetVariation.shift_velocity (physical_match κ _ hk (hq z) (hn z)) _ _
  rw [D,R t ht x,L]
  simp only [rawRHS,rawSource,rawOperator,Prod.fst_add,Prod.snd_add,Pi.add_apply,pushY,zero_add,
    gDiff,backG,spatial,gRate,gradY hv,smul_sub,sum_sub_distrib,speedB,fieldX]
  change velX κ (v z) (fieldY v i z) + ((∑ j, shift (v z).1.1 j • (spatialD v z j).2.1.2 i) +
    (liftG κ (v z).1.1 (spatialD v z i).2.1).1) = _
  unfold z
  abel

#print axioms dtY
end YTransport
end EMKG.Full.Geometry.Charged.Jets.Hyper
