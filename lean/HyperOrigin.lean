import HyperLink

/-! The exact flux derivative in charged first-order variables.
Its configuration contribution depends only on ∂X. In particular no
uncontrolled derivative of an individual component of A is required. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Hyper
open Physical Finset Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 480000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {κ e μ : ℝ} {X : V}


variable {f : Fields}

def vars (e : ℝ) (f : Fields) : SpaceTime → State := observe e ∘ fieldJet f

theorem observe_smooth (e : ℝ) : ContDiff ℝ ∞ (observe e) := by
  unfold observe low takeG connection
  fun_prop

theorem vars_smooth (e : ℝ) (hf : RegularFields f) : ContDiff ℝ ∞ (vars e f) :=
  (observe_smooth e).comp (jet_smooth hf)

def fixed (x : V) : OJet := ((x,0),0)

def origin (s : State) : OJet := fixed s.1.1 + put s.2

def originL : State →L[ℝ] OJet :=
  bounded {
    toFun := origin
    map_add' := by
      intro a b
      have U : fixed (a.1.1+b.1.1) = fixed a.1.1 + fixed b.1.1 := by simp [fixed]
      have V : put (a.2+b.2) = put a.2 + put b.2 := by simp [put]
      simp only [origin,Prod.fst_add,Prod.snd_add,U,V]
      abel
    map_smul' := by
      intro r a
      have U : fixed (r • a.1.1) = r • fixed a.1.1 := by simp [fixed]
      have V : put (r • a.2) = r • put a.2 := by simp [put]
      simp only [origin,Prod.smul_fst,Prod.smul_snd,U,V,smul_add,RingHom.id_apply] }

theorem origin_eq (s : State) : origin s = embed 0 (s.1.1,0,0) s.2 := by
  have P (i) : connection 0 (s.1.1,0,0) i = 0 := by simp [connection]
  simp [origin,fixed,put,embed,P]

def lowerFlux (κ : ℝ) (s : State) (i : Axis) : Fast :=
  takeFast (fderiv ℝ (jetFlux κ 0 0) (origin s) (fixed (s.2.1.2 i)))

def fastGradient (v : SpaceTime → State) (z : SpaceTime) (i : Axis) :=
  (spatialD v z i).2

theorem origin_flux (κ e μ : ℝ) (hf : RegularFields f) (z : SpaceTime) :
    takeFast (continuumFlux κ e μ f z) =
      takeFast (jetFlux κ 0 0 (origin (vars e f z))) := by
  have H := flux_high κ e μ (l:=(vars e f z).1) (hf.det z) (hf.lapse z) (vars e f z).2
  have E : embed e (vars e f z).1 (vars e f z).2 = fieldJet f z := embed_actual e f z
  rw [E] at H
  rw [origin_eq,flux_high κ 0 0 (l:=((vars e f z).1.1,0,0)) (hf.det z) (hf.lapse z)]
  exact H

#print axioms origin_flux
end EMKG.Full.Geometry.Charged.Jets.Hyper
