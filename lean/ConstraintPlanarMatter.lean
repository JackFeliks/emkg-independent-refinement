import ConstraintBase

/-! Pointwise product-rule identities for planar charged matter.
The inputs are independent real and two-component jets. Here y, px and yx
stand for covariant spatial derivatives of φ, p and y. In scalar contractions
the skew connection cancels, including in the differentiated Gauss law. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Planar
open Repair.Midpoint Repair.Midpoint.Gauge
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

variable (a Q u d l w n b nx bx E Ex e μ : ℝ) (φ p y px yx : Plane)

def rho (a Q E μ : ℝ) (φ p y : Plane) :=
  (dot p p + a*E^2 + Q*dot y y + μ^2*a*Q*dot φ φ)/2
def current (p y : Plane) := dot p y
def L (a Q E μ : ℝ) (φ : Plane) := a*(E^2 + μ^2*Q*dot φ φ)
def W (a Q μ : ℝ) (φ y : Plane) := Q*(dot y y + μ^2*a*dot φ φ)
def G (Ex e : ℝ) (φ p : Plane) := Ex + e*charge p φ

def ax (a u : ℝ) := 2*a*u
def Qx (Q d : ℝ) := 2*Q*d
def aT (a u l n b bx : ℝ) := 2*a*(n*l+b*u+bx)
def QT (Q d w n b : ℝ) := 2*Q*(n*w+b*d)
def ET (Q n b e : ℝ) (φ p y : Plane) :=
  -e*(n*Q*charge y φ + b*charge p φ)
def phiT (n b : ℝ) (p y : Plane) := n • p + b • y
def pT (a Q d n b nx bx μ : ℝ) (φ p y px yx : Plane) :=
  (nx*Q+n*Qx Q d) • y + (n*Q) • yx + bx • p + b • px - (n*a*Q*μ^2) • φ
def yT (a n b nx bx E e : ℝ) (φ p y px yx : Plane) :=
  nx • p + n • px + bx • y + b • yx + (e*n*a*E) • (-φ.2,φ.1)

def rhoD (a Q E μ : ℝ) (φ p y : Plane) (da dQ dE : ℝ) (dφ dp dy : Plane) :=
  dot p dp + da*E^2/2 + a*E*dE + dQ*dot y y/2 + Q*dot y dy +
    μ^2*((da*Q+a*dQ)*dot φ φ/2 + a*Q*dot φ dφ)

def rhoX (a Q u d E Ex μ : ℝ) (φ p y px yx : Plane) :=
  rhoD a Q E μ φ p y (ax a u) (Qx Q d) Ex y px yx
def currentX (p y px yx : Plane) := dot px y + dot p yx
def LX (a Q u d E Ex μ : ℝ) (φ y : Plane) :=
  ax a u*(E^2 + μ^2*Q*dot φ φ) + a*(2*E*Ex + μ^2*(Qx Q d*dot φ φ + 2*Q*dot φ y))

def rhoT (a Q u d l w n b nx bx E e μ : ℝ) (φ p y px yx : Plane) :=
  rhoD a Q E μ φ p y (aT a u l n b bx) (QT Q d w n b) (ET Q n b e φ p y)
    (phiT n b p y) (pT a Q d n b nx bx μ φ p y px yx) (yT a n b nx bx E e φ p y px yx)

def currentT (a Q d n b nx bx E e μ : ℝ) (φ p y px yx : Plane) :=
  dot (pT a Q d n b nx bx μ φ p y px yx) y + dot p (yT a n b nx bx E e φ p y px yx)

def ETx (Q d n b nx bx e : ℝ) (φ p y px yx : Plane) :=
  -e*((nx*Q+n*Qx Q d)*charge y φ+n*Q*(charge yx φ + charge y y) +
    bx*charge p φ + b*(charge px φ + charge p y))

def GT (a Q d n b nx bx e μ : ℝ) (φ p y px yx : Plane) :=
  ETx Q d n b nx bx e φ p y px yx +
    e*(charge (pT a Q d n b nx bx μ φ p y px yx) φ + charge p (phiT n b p y))

theorem rho_balance :
    rhoT a Q u d l w n b nx bx E e μ φ p y px yx =
      n*Q*currentX p y px yx + (2*nx*Q+2*n*Q*d)*current p y +
      b*rhoX a Q u d E Ex μ φ p y px yx + 2*bx*rho a Q E μ φ p y +
      n*(l*L a Q E μ φ+w*W a Q μ φ y) - b*a*E*G Ex e φ p := by
  simp only [rhoT,rhoX,rhoD,aT,QT,ET,pT,phiT,yT,rho,currentX,current,L,W,G,ax,Qx,
    dot,charge,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul]
  ring

theorem current_balance :
    currentT a Q d n b nx bx E e μ φ p y px yx =
      2*bx*current p y + b*currentX p y px yx +
      n*rhoX a Q u d E Ex μ φ p y px yx + 2*nx*rho a Q E μ φ p y -
      nx*L a Q E μ φ - n*LX a Q u d E Ex μ φ y +
      n*(u*L a Q E μ φ+d*W a Q μ φ y) + n*a*E*G Ex e φ p := by
  simp only [currentT,rhoX,rhoD,pT,yT,rho,currentX,current,L,W,LX,G,ax,Qx,
    dot,charge,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul]
  ring

theorem gauss_balance :
    GT a Q d n b nx bx e μ φ p y px yx = 0 := by
  simp only [GT,ETx,pT,phiT,charge,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

#print axioms rho_balance
#print axioms current_balance
#print axioms gauss_balance
end EMKG.Full.Geometry.Charged.Jets.Planar

