import RateMatterTrace

/-! Initial rate of the volume-weighted matter momentum, i.e. the
coefficient of the shift in the Hamiltonian density. No time constancy
of the solution's metric or matter is assumed. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical ScalarVariation Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

private theorem scalar_dot_rate {p q : ℝ → Plane} {u v : Plane}
    (P : HasDerivAt p u 0) (Q : HasDerivAt q v 0) :
    HasDerivAt (fun t => dot (p t) (q t)) (dot u (q 0) + dot (p 0) v) 0 := by
  have P₁ : HasDerivAt (fun t => (p t).1) u.1 0 := P.fst
  have P₂ : HasDerivAt (fun t => (p t).2) u.2 0 := P.snd
  apply ((P₁.fun_mul Q.fst).fun_add (P₂.fun_mul Q.snd)).congr_deriv
  unfold dot
  ring

variable (d : MagneticData) {T : ℝ} {f : Fields} (ht : 0 ≤ T) (hf : RegularFields f)
  (hp : PeriodicFields f) (eq : SliceEq f (d.fields 1 2 1))
  (law : VariationalLaw 1 2 1 T f) (x : Spatial)
include ht hf hp eq law

theorem matter_momentum_rate (j : Axis) :
    HasDerivAt (fun t => vol (f.X (t,x)) * matterMomentum 2 f j (t,x))
      (if j=0 then (deriv (deriv d.L) (x 0)-4*d.L (x 0))*deriv d.L (x 0) +
        d.P (x 0)*deriv d.P (x 0) + deriv d.B (x 0)*deriv (deriv d.B) (x 0)/4 -
        d.B (x 0)*deriv d.B (x 0) else 0) 0 := by
  have M := HasDerivAt.fun_sum (u:=Finset.univ) fun i _ =>
    (matter_E_rate d ht hf hp eq law x i).fun_mul (matter_curl_rate d ht hf hp eq law x j i)
  have S := scalar_dot_rate (matter_p_rate d ht hf hp eq law x)
    (matter_grad_rate d ht hf hp eq law x j)
  have C (z) : vol (f.X z) * matterMomentum 2 f j z =
      ((∑ i, f.E i z * (spatialD (f.A i) z j-spatialD (f.A j) z i)) +
        dot (f.p z) (chargedD 2 (f.A j z) (f.φ z) (spatialD f.φ z j))) :=
    mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hf.det z)).ne'
  simp only [C]
  apply (M.fun_add S).congr_deriv
  have A (i : Axis) (y) : f.A i (0,y) = (d.fields 1 2 1).A i (0,y) :=
    congrArg (fun u => u.2.1.1 i) (eq y)
  have F (y) : f.φ (0,y) = (1,0) := congrArg (fun u => u.2.1.2) (eq y)
  have D (i k : Axis) : spatialD (f.A i) (0,x) k =
      (if i=1 ∧ k=0 then deriv d.L (x 0) else 0) :=
    (spatial_trace (hf.A i) ((d.regular 1 2 1).A i) (A i) x k).trans (d.vector_deriv 1 2 1 i k _)
  have G : spatialD f.φ (0,x) j = 0 := by
    rw [spatial_trace hf.φ (hg:=contDiff_const (c:=((1,0) : Plane))) F]
    simp [spatialD]
  have P : f.p (0,x) = (d.P (x 0),-deriv d.B (x 0)/2) := congrArg (fun u => u.2.2.2) (eq x)
  simp only [D,G,A,F,P,mul_zero,add_zero,Fin.sum_univ_three]
  fin_cases j <;> simp (config := {decide := true}) [MagneticData.fields,chargedD,dot] <;> ring

#print axioms matter_momentum_rate
end EMKG.Full.Geometry.Charged.Jets.ADM
