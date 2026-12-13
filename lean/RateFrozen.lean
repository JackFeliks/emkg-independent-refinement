import RateDensity
import RateMatterTrace

/-! Evolve all matter fields while keeping the metric parameter of the
energy at its initial value. The charged gradient, scalar momentum, and
mass contributions cancel pointwise on the initial slice. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical ScalarVariation Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

private theorem energyAt_flat {X : V} (h : q X = 1) (f : Fields) (z : SpaceTime) :
    energyAt X f z =
     ((∑ i, f.E i z * f.E i z) + dot (f.p z) (f.p z)) / 2 +
     1/4 * (∑ i, ∑ j, (spatialD (f.A j) z i - spatialD (f.A i) z j) *
       (spatialD (f.A j) z i - spatialD (f.A i) z j)) +
     1/2 * ((∑ i, dot (chargedD 2 (f.A i z) (f.φ z) (spatialD f.φ z i))
       (chargedD 2 (f.A i z) (f.φ z) (spatialD f.φ z i))) + dot (f.φ z) (f.φ z)) := by
  have v : vol X = 1 := by simp [vol,h]
  have I (i j : Axis) : inv X i j = (1:Mat) i j := by simp [inv,h]
  simp [energyAt,h,v,I,Matrix.one_apply]

private theorem norm_rate {p : ℝ → Plane} {u : Plane} (P : HasDerivAt p u 0) :
    HasDerivAt (fun t => dot (p t) (p t)) (2*dot (p 0) u) 0 := by
  have P₁ : HasDerivAt (fun t => (p t).1) u.1 0 := P.fst
  have P₂ : HasDerivAt (fun t => (p t).2) u.2 0 := P.snd
  apply ((P₁.fun_mul P₁).fun_add (P₂.fun_mul P₂)).congr_deriv
  unfold dot
  ring

variable (d : MagneticData) {T : ℝ} {f : Fields} (ht : 0 ≤ T) (hf : RegularFields f)
  (hp : PeriodicFields f) (eq : SliceEq f (d.fields 1 2 1))
  (law : VariationalLaw 1 2 1 T f) (x : Spatial)
include ht hf hp eq law

theorem frozen_rate :
    HasDerivAt (fun t => energyAt (f.X (0,x)) f (t,x)) 0 0 := by
  have X : f.X (0,x) = (d.fields 1 2 1).X (0,x) := congrArg (fun u => u.1.1) (eq x)
  have Q : q (f.X (0,x)) = 1 := by rw [X,d.metric_value]
  have E := HasDerivAt.fun_sum (u:=Finset.univ) fun i _ =>
    (matter_E_rate d ht hf hp eq law x i).fun_mul (matter_E_rate d ht hf hp eq law x i)
  have B := HasDerivAt.fun_sum (u:=Finset.univ) fun i _ =>
    HasDerivAt.fun_sum (u:=Finset.univ) fun j _ =>
      (matter_curl_rate d ht hf hp eq law x i j).fun_mul (matter_curl_rate d ht hf hp eq law x i j)
  have P := norm_rate (matter_p_rate d ht hf hp eq law x)
  have G := HasDerivAt.fun_sum (u:=Finset.univ) fun i _ =>
    norm_rate (matter_grad_rate d ht hf hp eq law x i)
  have F := norm_rate (matter_phi_rate d ht hf hp eq law x)
  simp only [energyAt_flat Q]
  apply ((((E.fun_add P).div_const 2).fun_add (B.const_mul (1/4))).fun_add
    ((G.fun_add F).const_mul (1/2))).congr_deriv
  have A (i : Axis) : f.A i (0,x) = if i=1 then d.L (x 0) else 0 :=
    congrArg (fun u => u.2.1.1 i) (eq x)
  have e0 (i : Axis) : f.E i (0,x) = if i=0 then d.B (x 0) else 0 :=
    congrArg (fun u => u.2.2.1 i) (eq x)
  have f0 (y) : f.φ (0,y) = (1,0) := congrArg (fun u => u.2.1.2) (eq y)
  have D (i : Axis) : spatialD f.φ (0,x) i = 0 := by
    rw [spatial_trace hf.φ (hg:=contDiff_const (c:=((1,0) : Plane))) f0]
    simp [spatialD]
  have p0 : f.p (0,x) = (d.P (x 0),-deriv d.B (x 0)/2) := congrArg (fun u => u.2.2.2) (eq x)
  simp (config := {decide := true}) [D,A,e0,f0,p0,Fin.sum_univ_three,chargedD,dot]
  ring

#print axioms frozen_rate
end EMKG.Full.Geometry.Charged.Jets.ADM
