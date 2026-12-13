import ExactPath
import SignedTransfer

/-! A real-linear spatial sampler. Only the edge integral requires a
restriction to regular inputs. We extend that functional algebraically
from continuous edge traces. The extension has no analytic meaning on
arbitrary discontinuous traces and no continuity there is asserted. -/

noncomputable section
namespace EMKG.Full.PositiveStep
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

private def traces : Submodule ℝ (ℝ → ℝ) where
  carrier := {u | Continuous u}
  zero_mem' := continuous_const
  add_mem' := fun {u v} hu hv => (show Continuous u from hu).add (show Continuous v from hv)
  smul_mem' := fun a u hu =>
    (show Continuous (fun _ : ℝ => a) from continuous_const).smul (show Continuous u from hu)

private def traceIntegral : traces →ₗ[ℝ] ℝ where
  toFun u := ∫ θ in (0:ℝ)..1, u.val θ
  map_add' u v := by
    have hu : Continuous u.val := u.property
    have hv : Continuous v.val := v.property
    exact intervalIntegral.integral_add (hu.intervalIntegrable _ _) (hv.intervalIntegrable _ _)
  map_smul' a u := intervalIntegral.integral_smul a u.val

private def extendedIntegral : (ℝ → ℝ) →ₗ[ℝ] ℝ :=
  Classical.choose traceIntegral.exists_extend

private theorem extendedIntegral_eq (u : ℝ → ℝ) (hu : Continuous u) :
    extendedIntegral u = ∫ θ in (0:ℝ)..1, u θ := by
  have ext : extendedIntegral.comp traces.subtype = traceIntegral :=
    Classical.choose_spec traceIntegral.exists_extend
  exact DFunLike.congr_fun ext (⟨u,hu⟩ : traces)

private def tracePoint (n : ℕ) (x : Grid n) (i : Axis) (θ : ℝ) : Spatial :=
  location n x + (θ*spacing n) • (direction i).2

def sliceSampler (n : ℕ) : (Spatial → CanonicalPoint) →ₗ[ℝ] Phase (Grid n) where
  toFun u :=
    ((fun x => (u (location n x)).1.1,fun x => (u (location n x)).1.2),
     (fun i x => extendedIntegral (fun θ => (u (tracePoint n x i θ)).2.1.1 i),
      fun x => (u (location n x)).2.1.2),
     (fun i x => (u (location n x + (spacing n/2) • (direction i).2)).2.2.1 i,
      fun x => (u (location n x)).2.2.2))
  map_add' u v := by
    refine Prod.ext rfl (Prod.ext (Prod.ext ?_ rfl) rfl)
    funext i x
    exact extendedIntegral.map_add (fun θ => (u (tracePoint n x i θ)).2.1.1 i)
      (fun θ => (v (tracePoint n x i θ)).2.1.1 i)
  map_smul' a u := by
    refine Prod.ext rfl (Prod.ext (Prod.ext ?_ rfl) rfl)
    funext i x
    exact extendedIntegral.map_smul a (fun θ => (u (tracePoint n x i θ)).2.1.1 i)

theorem sliceSampler_eq_of_continuous (n : ℕ) (g : Fields) (s : ℝ)
    (hg : ∀ i, Continuous (g.A i)) :
    sliceSampler n (canonicalSlice g s) = samplePhase g n s := by
  refine Prod.ext rfl (Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl))
  · funext i x
    change extendedIntegral (fun θ => g.A i (s,tracePoint n x i θ)) =
      edgeAverage (g.A i) (direction i) (spacing n,s,location n x)
    have hc : Continuous (fun θ => g.A i (s,tracePoint n x i θ)) :=
      (hg i).comp (by unfold tracePoint; fun_prop)
    rw [extendedIntegral_eq _ hc]
    simp only [edgeAverage,tracePoint,direction,Prod.smul_mk,smul_zero,Prod.mk_add_mk,add_zero]
  · funext i x
    change g.E i (s,location n x + (spacing n/2) • (direction i).2) =
      g.E i ((s,location n x) + (spacing n/2) • direction i)
    simp only [direction,Prod.smul_mk,smul_zero,Prod.mk_add_mk,add_zero]

theorem sliceSampler_eq (n : ℕ) (g : Fields) (s : ℝ) (hg : RegularFields g) :
    sliceSampler n (canonicalSlice g s) = samplePhase g n s :=
  sliceSampler_eq_of_continuous n g s (fun i => (hg.A i).continuous)

#print axioms sliceSampler
#print axioms sliceSampler_eq_of_continuous
#print axioms sliceSampler_eq
end EMKG.Full.PositiveStep
