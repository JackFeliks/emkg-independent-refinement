import DiagCore

noncomputable section
namespace EMKG.Branch

theorem DStage.momentum_scaled {x N q H r φ w} (a : DStage x N q H r φ w) (i : Fin 3) :
    6*x*momD H r i = (1-1/q i) - (1-1/N) - ((1-1/q 0)+(1-1/q 1)+(1-1/q 2))/2 := by
  rw [a.lapse, a.metric i, a.metric 0, a.metric 1, a.metric 2]
  unfold momD thetaD
  ring

theorem diagonal_factor {k N q} (h : Diagonal k N q) (i j : Fin 3) :
    (q i - q j)*diagCoeff k N q i j = 0 := by
  rcases h with ⟨_,hq,H,r,φ,w,a⟩
  let x := k*N/2
  let b := fun u => 1-1/q u
  let W := (b 0+b 1+b 2)/2
  have E (u : Fin 3) :
      (b u - (1-1/N) - W) * (1+b u) + 2*x*q u/diagV q = 3*x^2*lagD H r φ w := by
    have hu := a.momentum u
    rw [← a.metric u] at hu
    have hmu : 6*x*momD H r u = b u - (1-1/N) - W := a.momentum_scaled u
    rw [← hmu]
    dsimp [b,x]
    linear_combination 6 * (k*N/2) * hu
  have h₁ : (b i - b j)*(1/N - W + b i + b j) + 2*x*(q i - q j)/diagV q = 0 := by
    linear_combination E i - E j
  have hi : 0 < q i := by linarith [hq i]
  have hj : 0 < q j := by linarith [hq j]
  have hb : (b i - b j)*q i*q j = q i - q j := by
    dsimp [b]
    field_simp
    ring
  change (q i - q j)*(1/N - W + b i + b j + k*N*q i*q j/diagV q) = 0
  calc
    _ = ((b i - b j)*q i*q j)*(1/N - W + b i + b j) +
        (q i - q j)*(k*N*q i*q j/diagV q) := by rw [hb, mul_add]
    _ = 0 := by
      dsimp [x] at h₁
      linear_combination q i * q j * h₁

end EMKG.Branch
