import Stable
import EdgeVariation
import Neighbour
import LocalSource

/-! No inverse power of the mesh in the difference of the nonlinear wave
sources. The comparison uses the full compatible observation norm. The
seven sites of a star are counted with multiplicity on small grids. -/
noncomputable section
namespace EMKG.Full
open Relative Repair.JetVariation
open Repair.Midpoint.Gauge (Shifts)
open Physical (coeff wave q N)
set_option maxHeartbeats 280000
set_option synthInstance.maxHeartbeats 80000

structure Region where
  S : Set Jet
  hc : IsCompact S
  hv : Convex ℝ S
  hs : ∀ j ∈ S, Domain j
  R : ℝ
  hr : 0 ≤ R
  size : ∀ j ∈ S, ‖j‖ ≤ R

def Region.chart (U : Region) : Set V := (fun j : Jet => j.2.1.1) '' U.S

theorem Region.compact (U : Region) : IsCompact U.chart :=
  U.hc.image (by fun_prop : Continuous (fun j : Jet => j.2.1.1))

theorem Region.convex (U : Region) : Convex ℝ U.chart := by
  rintro _ ⟨j,hj,rfl⟩ _ ⟨k,hk,rfl⟩ a b ha hb he
  exact ⟨_, U.hv hj hk ha hb he, rfl⟩

theorem Region.good (U : Region) (X : V) (hx : X ∈ U.chart) : 0 < (q X).det ∧ 0 < N X := by
  obtain ⟨j,hj,rfl⟩ := hx
  exact U.hs _ hj

structure Sample (U : Region) where
  G : Type
  [finite : Fintype G]
  T : Shifts G
  h : ℝ
  x : G
  y : Bool → Phase G
  mem : ∀ b x, slots (base h) (J T h) (y b) x ∈ U.S

namespace Sample
attribute [local instance] finite
variable {U : Region}
def δ (d : Sample U) := nearError d.T d.h (d.y true) (d.y false) d.x
def a (d : Sample U) := (2*d.h)⁻¹
def X (d : Sample U) (b : Bool) := (d.y b).1.1
def P (d : Sample U) (b : Bool) := (d.y b).1.2
def yy (d : Sample U) (b : Bool) := Y d.T d.a (d.X b)
def zz (d : Sample U) (b : Bool) := Z d.T d.a (d.X b)
def obs (d : Sample U) (b : Bool) (x : d.G) := slots (base d.h) (J d.T d.h) (d.y b) x
def next (i : I) (s : Bool) (d : Sample U) : d.G :=
  if s then d.T i d.x else (d.T i).symm d.x

theorem δpos (d : Sample U) : 0 ≤ δ d := nearError_nonneg _ _ _ _ _
theorem center (d : Sample U) :
    localError d.T d.h (d.y true) (d.y false) d.x ≤ δ d := local_le_near _ _ _ _ _
theorem neighbour (i : I) (s : Bool) (d : Sample U) :
    localError d.T d.h (d.y true) (d.y false) (next i s d) ≤ δ d := by
  cases s
  · exact backward_le_near _ _ _ _ _ i
  · exact forward_le_near _ _ _ _ _ i

theorem within (d : Sample U) (b : Bool) (x : d.G) : d.X b x ∈ U.chart := by
  refine ⟨d.obs b x, d.mem b x, ?_⟩
  rw [obs, slots_eq]
  rfl

theorem grav_size (d : Sample U) (b : Bool) (x : d.G) :
    ‖observeG d.T d.h x (d.y b).1‖ ≤ U.R := by
  have hh := U.size _ (d.mem b x)
  rw [slots_eq] at hh
  exact (norm_fst_le _).trans ((norm_snd_le _).trans hh)

theorem pSize (d : Sample U) (b : Bool) (x : d.G) : ‖d.P b x‖ ≤ U.R :=
  (norm_fst_le _).trans ((norm_snd_le _).trans (d.grav_size b x))
theorem ySize (d : Sample U) (b : Bool) (x : d.G) (i : I) : ‖d.yy b x i‖ ≤ U.R :=
  (norm_le_pi_norm _ i).trans ((norm_fst_le _).trans
    ((norm_snd_le _).trans ((norm_snd_le _).trans (d.grav_size b x))))
theorem zSize (d : Sample U) (b : Bool) (x : d.G) (i : I) : ‖d.zz b x i‖ ≤ U.R :=
  (norm_le_pi_norm _ i).trans ((norm_snd_le _).trans
    ((norm_snd_le _).trans ((norm_snd_le _).trans (d.grav_size b x))))

theorem edgeSize (i : I) (s : Bool) (d : Sample U) (b : Bool) :
    ‖d.a • (d.X b (next i s d) - d.X b d.x)‖ ≤ U.R := by
  have h := edge_size d.T d.h (d.y b) d.x i U.R (d.ySize b d.x i) (d.zSize b d.x i)
  cases s
  · exact h.2
  · exact h.1

theorem edgeDiff (i : I) (s : Bool) (d : Sample U) :
    ‖d.a • ((d.X true (next i s d) - d.X true d.x) -
      (d.X false (next i s d) - d.X false d.x))‖ ≤ d.δ := by
  cases s
  · exact (backward_edge_le_local _ _ _ _ _ i).trans d.center
  · exact (forward_edge_le_local _ _ _ _ _ i).trans d.center

theorem obsStable : Stable (δ (U := U)) (fun d b => d.obs b d.x) := by
  apply Stable.of_bounds U.hr zero_le_one (fun d b => U.size _ (d.mem b d.x)) _ δpos
  intro d
  rw [one_mul]
  rw [slots_sub_norm]
  exact d.center

theorem xStable : Stable (δ (U := U)) (fun d b => d.X b d.x) := by
  apply Stable.of_bounds U.hr zero_le_one _ _ δpos
  · exact fun d b => (norm_fst_le _).trans (d.grav_size b d.x)
  · intro d
    rw [one_mul]
    exact (X_le_local _ _ _ _ _).trans d.center

theorem pStable (i : I) (s : Bool) :
    Stable (δ (U := U)) (fun d b => d.P b (next i s d)) := by
  apply Stable.of_bounds U.hr zero_le_one (fun d b => d.pSize b _) _ δpos
  intro d
  rw [one_mul]
  exact (P_le_local _ _ _ _ _).trans (neighbour i s d)

theorem yStable (i j : I) (s : Bool) :
    Stable (δ (U := U)) (fun d b => d.yy b (next i s d) j) := by
  apply Stable.of_bounds U.hr zero_le_one (fun d b => d.ySize b _ j) _ δpos
  intro d
  rw [one_mul]
  exact (Y_le_local _ _ _ _ _ j).trans (neighbour i s d)

theorem zStable (i j : I) (s : Bool) :
    Stable (δ (U := U)) (fun d b => d.zz b (next i s d) j) := by
  apply Stable.of_bounds U.hr zero_le_one (fun d b => d.zSize b _ j) _ δpos
  intro d
  rw [one_mul]
  exact (Z_le_local _ _ _ _ _ j).trans (neighbour i s d)

def SmoothOp (U : Region) (M : V → Op) := ∀ X ∈ U.chart, ContDiffAt ℝ 2 M X

theorem increment (M : V → Op) (h : SmoothOp U M) (i : I) (s : Bool) :
    Stable (δ (U := U)) (fun d b =>
      d.a • (M (d.X b (next i s d)) - M (d.X b d.x))) := by
  obtain ⟨C,hC,hb⟩ := edge_variation M U.chart U.compact U.convex h U.R U.hr
  have h₀ (d : Sample U) (b : Bool) :=
    hb d.a _ _ (d.within b d.x) (d.within b (next i s d)) (edgeSize i s d b)
  refine ⟨C,hC,fun d => ⟨fun b => (h₀ d b).1, ?_⟩⟩
  exact (h₀ d true).2 _ _ _ (d.within false _) (d.within false _)
    ((X_le_local _ _ _ _ _).trans d.center)
    ((X_le_local _ _ _ _ _).trans (neighbour i s d)) (edgeDiff i s d)

theorem operator (M : V → Op) (h : SmoothOp U M) :
    Stable (δ (U := U)) (fun d b => M (d.X b d.x)) :=
  xStable.compose M _ U.compact U.convex (fun x hx => (h x hx).of_le (by norm_num))
    (fun d b => d.within b d.x) δpos

theorem centered (i : I) (M : V → Op) (h : SmoothOp U M)
    (f : (d : Sample U) → Bool → d.G → V)
    (hf : ∀ s, Stable δ (fun d b => f d b (next i s d))) :
    Stable δ (fun d b => commD (d.T i) d.a (fun x => M (d.X b x)) (f d b) d.x) := by
  have hh := ((increment M h i true).clm_apply (hf true)).sub
    ((increment M h i false).clm_apply (hf false))
  simp only [commD, smul_sub]
  exact hh

theorem complementary (i : I) (M : V → Op) (h : SmoothOp U M)
    (f : (d : Sample U) → Bool → d.G → V)
    (hf : ∀ s, Stable δ (fun d b => f d b (next i s d))) :
    Stable δ (fun d b => commR (d.T i) d.a (fun x => M (d.X b x)) (f d b) d.x) := by
  have hh := ((increment M h i true).clm_apply (hf true)).add
    ((increment M h i false).clm_apply (hf false))
  simp only [commR, smul_add]
  exact hh

theorem row (i : I) (M : V → Op) (L : I → V → Op) (hm : SmoothOp U M)
    (hl : ∀ j, SmoothOp U (L j)) :
    Stable (δ (U := U)) (fun d b => rowComm (d.T i) d.a (fun x => M (d.X b x))
      (fun j x => L j (d.X b x)) (d.P b) (d.yy b) d.x) := by
  unfold rowComm
  apply Stable.add (centered i M hm P (pStable i))
  apply Stable.sum
  intro j
  exact centered i (L j) (hl j) (fun d b x => d.yy b x j) (yStable i j)

variable (U) (κ e μ : ℝ)
theorem blockSmooth (l r : V →L[ℝ] Physical.Fibre) :
    SmoothOp U (fun x => Physical.block l r (Physical.fibreHessian κ x)) := by
  intro x hx
  have hb : ContDiff ℝ 2 (Physical.block l r) := by apply ContinuousLinearMap.contDiff
  exact hb.contDiffAt.comp x (Physical.hessian_order 2 κ x (U.good x hx).1 (U.good x hx).2)

theorem kin : SmoothOp U (coeff κ).K := blockSmooth U κ Physical.inP Physical.inP
theorem mix (i : I) : SmoothOp U ((coeff κ).M i) := blockSmooth U κ Physical.inP (Physical.inY i)
theorem gauge (i : I) : SmoothOp U ((wave κ).A i) :=
  fun x hx => gauge_order 2 κ _ (U.good x hx).1 (U.good x hx).2 i
theorem drift (i : I) : SmoothOp U (fun x => (wave κ).β i x • ContinuousLinearMap.id ℝ V) := by
  intro x _
  exact (Physical.cd_shift (X := fun z => z) contDiffAt_id i).smul contDiffAt_const
def dualOp : Op →L[ℝ] Op where
  toFun := ContinuousLinearMap.adjoint
  map_add' := map_add _
  map_smul' r u := by rw [map_smulₛₗ]; rfl
  cont := ContinuousLinearMap.adjoint.continuous

theorem transposed (i : I) :
    SmoothOp U (fun x => ContinuousLinearMap.adjoint ((coeff κ).M i x)) := by
  intro x hx
  exact (dualOp.contDiff (n := 2)).contDiffAt.comp x (mix U κ i x hx)

theorem xCom (i : I) : Stable (δ (U := U)) (fun d b =>
    xComm d.T d.a (coeff κ) (d.X b) (d.P b) d.x i) :=
  row i _ _ (kin U κ) (mix U κ)
theorem wCom (i : I) : Stable (δ (U := U)) (fun d b =>
    wComm d.T d.a (coeff κ) (wave κ) (d.X b) (d.P b) d.x i) :=
  row i _ _ (kin U κ) (gauge U κ)
theorem pRow (H : Coeff) (i : I)
    (ht : SmoothOp U (fun x => ContinuousLinearMap.adjoint (H.M i x)))
    (hb : ∀ j, SmoothOp U (H.B i j)) :
    Stable (δ (U := U)) (fun d b => pComm d.T d.a H (d.X b) (d.P b) d.x i) :=
  row i (fun x => ContinuousLinearMap.adjoint (H.M i x)) (H.B i) ht hb

theorem pCom (i : I) : Stable (δ (U := U)) (fun d b =>
    pComm d.T d.a (coeff κ) (d.X b) (d.P b) d.x i) :=
  pRow U (coeff κ) i (transposed U κ i)
    (fun j => blockSmooth U κ (Physical.inY i) (Physical.inY j))
theorem zCom (i : I) : Stable (δ (U := U)) (fun d b =>
    zComm d.T d.a (coeff κ) (d.X b) d.x i) :=
  complementary i ((coeff κ).C i) (blockSmooth U κ (Physical.inZ i) (Physical.inZ i))
    (fun d b x => d.zz b x i) (zStable i i)

theorem transportD (i j : I) : Stable (δ (U := U)) (fun d b =>
    commD (d.T i) d.a (transportOp (wave κ) (d.X b) j) (fun x => d.yy b x j) d.x) :=
  centered i _ (drift U κ j) (fun d b x => d.yy b x j) (yStable i j)
theorem transportR (i j : I) : Stable (δ (U := U)) (fun d b =>
    commR (d.T i) d.a (transportOp (wave κ) (d.X b) j) (fun x => d.yy b x j) d.x) :=
  complementary i _ (drift U κ j) (fun d b x => d.yy b x j) (yStable i j)

theorem localStable : Stable (δ (U := U)) (fun d b =>
    sourceAt d.T d.h κ e μ (d.y b) d.x) := by
  have he : (fun (d : Sample U) b => sourceAt d.T d.h κ e μ (d.y b) d.x) =
      fun d b => localSource κ e μ (d.obs b d.x) := by
    funext d b
    exact sourceAt_eq _ _ _ _ _ _ _ (U.hs _ (d.mem b d.x))
  rw [he]
  exact obsStable.compose _ _ U.hc U.hv (fun j hj => localSource_order 1 κ e μ j (U.hs _ hj))
    (fun d b => d.mem b d.x) δpos

theorem remainder : Stable (δ (U := U)) (fun d b =>
    remainderW d.T d.a (coeff κ) (wave κ) (matter d.T d.h e μ (d.y b).2) (d.X b) (d.P b) d.x) := by
  unfold remainderW
  apply Stable.add (localStable U κ e μ)
  apply Stable.sum
  intro i
  have hk := operator _ (kin U κ)
  have ha := operator _ (gauge U κ i)
  have hb := operator _ (drift U κ i)
  have hw := hb.clm_apply (wCom U κ i)
  simp only [smul_apply, ContinuousLinearMap.id_apply] at hw
  exact (((hk.clm_apply (pCom U κ i)).sub (hk.clm_apply (zCom U κ i))).add
    (ha.clm_apply (xCom U κ i))).sub hw

end Sample
end EMKG.Full
