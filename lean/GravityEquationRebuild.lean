import GravityEquationContinuum

noncomputable section
namespace EMKG.Full.GravityEquation
open Physical Relative Repair.Midpoint Repair.Midpoint.Gauge
open MatterSymbol (regular smooth_density jet_regular axis flux_direction)
open GravitySymbol (Input)
open Repair.JetVariation (velocity fluxD)
open scoped ContDiff RealInnerProductSpace
set_option maxHeartbeats 3400000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

open CoupledSymbol (State Stationary)

/-! The 69-component formulation is closed. On genuine fields no
independent copy of a Hamiltonian jet is required. Conversely the
canonical rates can be read from the 69 equations without solving for
the derivative coordinates. -/

def unpack : Stationary →L[ℝ] V × Plane := bounded {
  toFun := fun u => (WithLp.toLp 2 (fun i : Fin 10 => u (Fin.castAdd 2 i)),u 10,u 11)
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl }

@[simp] theorem unpack_pack (x : V × Plane) : unpack (pack x) = x := by
  refine Prod.ext ?_ rfl
  ext i
  fin_cases i <;> rfl

@[simp] theorem pack_unpack (x : Stationary) : pack (unpack x) = x := by
  ext i
  fin_cases i <;> rfl

def extract : OJet →L[ℝ] State := bounded {
  toFun := fun j => (pack (j.1.1,j.2.1.1),project j,matterProjection j)
  map_add' := by
    intro x y
    refine Prod.ext ?_ (Prod.ext rfl (map_add matterProjection x y))
    exact map_add pack (x.1.1,x.2.1.1) (y.1.1,y.2.1.1)
  map_smul' := by
    intro c x
    refine Prod.ext ?_ (Prod.ext rfl (map_smul matterProjection c x))
    exact map_smul pack c (x.1.1,x.2.1.1) }

def rebuild : State →L[ℝ] OJet := bounded {
  toFun := fun x => (((unpack x.1).1,x.2.1.1,x.2.1.2,0), ((unpack x.1).2,x.2.2.2.1),
    (x.2.2.1,x.2.2.2.2.2.1),(0,x.2.2.2.2.1),MatterSymbol.skewB x.2.2.2.2.2.2)
  map_add' := by
    intro x y
    have eq (a b : MatterSymbol.Vec) :
        MatterSymbol.skewB (a+b) = MatterSymbol.skewB a + MatterSymbol.skewB b := by
      funext i j
      fin_cases i <;> fin_cases j <;> simp [MatterSymbol.skewB,add_comm]
    simp only [Prod.fst_add,Prod.snd_add,Prod.mk_add_mk,map_add,add_zero,eq]
  map_smul' := by
    intro t x
    simp only [Prod.smul_fst,Prod.smul_snd,Prod.smul_mk,map_smul,smul_zero,
      MatterSymbol.skew_smul,RingHom.id_apply] }

theorem extract_rebuild (x : State) : extract (rebuild x) = x := by
  refine Prod.ext (pack_unpack x.1) (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl
    (Prod.ext rfl (Prod.ext rfl ?_)))))
  funext i
  fin_cases i <;> rfl

theorem extract_jet (f : Fields) (z : SpaceTime) : extract (fieldJet f z) = state f z := rfl

theorem rebuild_state (f : Fields) (z : SpaceTime) : rebuild (state f z) = fieldJet f z := by
  have hp := unpack_pack (f.X z,f.φ z)
  refine Prod.ext (Prod.ext (congrArg (fun x : V × Plane => x.1) hp) rfl)
    (Prod.ext (Prod.ext (congrArg (fun x : V × Plane => x.2) hp) rfl) (Prod.ext rfl (Prod.ext rfl ?_)))
  let d := fun i j => spatialD (f.A j) z i
  change MatterSymbol.skewB ![d 1 2-d 2 1,d 2 0-d 0 2,d 0 1-d 1 0] =
    fun i j => d i j-d j i
  funext i j
  fin_cases i <;> fin_cases j <;> simp [MatterSymbol.skewB]

def canonical (x : State) : CanonicalPoint :=
  (((unpack x.1).1,x.2.1.1), (x.2.2.1,(unpack x.1).2), x.2.2.2.2.2.1,x.2.2.2.1)

theorem canonical_rate (u : SpaceTime → CanonicalPoint) (z : SpaceTime) :
    canonical (coupledRate u z) = u z := by
  simp only [canonical,coupledRate,unpack_pack]
  rfl

theorem state_time (f : Fields) (hf : RegularFields f) (z : SpaceTime) :
    fderiv ℝ (state f) z timeAxis = coupledRate (timeField f) z := by
  rw [state_d f hf,time_kinematics f hf,matter_time f hf]
  rfl

#print axioms unpack_pack
#print axioms pack_unpack
#print axioms extract_rebuild
#print axioms extract_jet
#print axioms rebuild_state
#print axioms canonical_rate
#print axioms state_time
end EMKG.Full.GravityEquation
