import CanonicalEnergy

/-! Entry to the convergence theorem's Realizes predicate. The two
velocities are represented separately by the filtered first order
equations. The coefficient kernels are those of the physical blocks. -/
noncomputable section
namespace EMKG.Uniform.Projection
open Finset TimeRef
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {s m : ℕ} {C b L : ℝ}

def rhs (s : ℕ) (R : H →L[ℝ] H) (A : Coeff H) (u f : Band m → H) : Modes (Band m) H :=
  J (mode m) (taper m) ((∑ a, multiply s (mode m) (A a)
    (fun j => ((mode m j a : ℤ) : ℝ) • R (u j))) + weighted s (mode m) f)

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W]

theorem Data.realizes (q : Data H (s+1) C b L) (hs : 4 ≤ s) (hc : 0 ≤ C)
    (mom : Moment C) (hm : 0 < (m:ℝ)) (F : Form V)
    (I : V →ₗᵢ[ℝ] Modes (Band m) H) (z y x : V) (w : W)
    (u v f g : Band m → H) (N : Coeff H)
    (metric : ∀ a d, F a d = inner ℝ
      (restrict (mode m) (multiplier q.M (extend (mode m) (I a)))) (I d))
    (diff : weighted (s+1) (mode m) (u-v) = J (mode m) (taper m) (I z))
    (left : I y = rhs (s+1) q.R q.β u f) (right : I x = rhs (s+1) q.R N v g)
    (weak : ‖w‖ = ‖rhs s q.R q.β u f‖)
    (rough : Size (s+1) (mode m) (fun j => ‖u j‖) L)
    (smooth : Size (s+2) (mode m) (fun j => ‖v j‖) L)
    (change : ∀ a, Budget (s+1) (differences m) (fun d => ‖q.β a d-N a d‖) (L*‖z‖))
    (source : Size (s+1) (mode m) (fun j => ‖f j-g j‖) (L*‖z‖))
    (low : Size s (mode m) (fun j => ‖f j‖) L) :
    Realizes s m C L F z y x w := by
  have ht := Nat.le_succ_of_le hs
  let p := (q.physical ht mom hm).toCore ht hc mom
  have symb (a : Fin 3) (r : Modes (Band m) H) (i : Band m) :
      p.P (p.B a (p.E r)) i = ∑ j, q.β a (mode m i - mode m j) (r j) :=
    (multiplier_spec (q.β a) mom ht q.hb (q.sobB a)).2.columns.finite (mode m) r (mode m i)
  have bd (a : Fin 3) : Budget (s+1) (differences m) (fun d => ‖q.β a d‖) L :=
    (q.sobB a _).trans (pow_le_pow_left₀ q.hb q.le 2)
  have ch := change
  have src := source
  rw [← I.norm_map z] at ch src
  let d : Stage p (I z) := ⟨u,v,f,g,q.β,N,diff,smooth,bd,ch,src,symb,
    retract (mode m) (mode_inj m)⟩
  exact ⟨Band m,H,Ambient H,_,_,_,_,_,p,I,d,metric,left,right,weak,rough,low⟩

#print axioms Data.realizes
end EMKG.Uniform.Projection
