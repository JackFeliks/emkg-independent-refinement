import ConstraintBase

/-! Hamiltonian constraint and longitudinal momentum in plane symmetry.
The normalizations are -volume² and -2 volume. The differentiated
rates retain the force from varying the volume at fixed lapse. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Planar
open Set Filter Physical Repair.Midpoint Repair.Midpoint.Gauge
open scoped ContDiff Topology Matrix
set_option maxHeartbeats 5200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

def scalarP (κ Q u d d1 l w H : ℝ) :=
  -2*l*w-w^2/2 + Q*(2*d1+3/2*d^2-2*u*d)+κ*H
def momentumP (κ u d l w w1 J : ℝ) :=
  2*w1-2*w*u-(2*l+w)*d+κ*J
def scalarD (κ Q u d d1 l w Qs us ds d1s ls ws Hs : ℝ) :=
  -2*(ls*w+l*ws)-w*ws + Qs*(2*d1+3/2*d^2-2*u*d)+
    Q*(2*d1s+3*d*ds-2*(us*d+u*ds))+κ*Hs
def momentumD (κ u d l w us ds ls ws w1s Js : ℝ) :=
  2*w1s-2*(ws*u+w*us)-(2*ls+ws)*d-(2*l+w)*ds+κ*Js

def uRate (b b1 b2 n n1 u u1 l l1 : ℝ) := b*u1+b1*u+b2+n*l1+n1*l
def dRate (b b1 n n1 d d1 w w1 : ℝ) := b*d1+b1*d+n*w1+n1*w
def dRateX (b b1 b2 n n1 n2 d d1 d2 w w1 w2 : ℝ) :=
  b*d2+2*b1*d1+b2*d+n*w2+2*n1*w1+n2*w
def lRate (κ b b1 n n1 n2 Q u u1 d d1 l l1 L W C : ℝ) :=
  b*l1+b1*l + Q*(n*(2*d1+3/2*d^2+u1)+n1*(u+2*d)+n2) +
    n*(κ*(2*W-L)-C)/4
def wRate (κ b b1 n n1 Q d d1 w w1 L C : ℝ) :=
  b*w1+b1*w + Q*(n*(d1+2*d^2)+n1*d) + n*(κ*L-C)/2
def wRateX (κ b b1 b2 n n1 n2 Q Q1 d d1 d2 w w1 w2 L L1 C C1 : ℝ) :=
  b*w2+2*b1*w1+b2*w + Q1*(n*(d1+2*d^2)+n1*d) +
  Q*(n1*(d1+2*d^2)+n*(d2+4*d*d1)+n2*d+n1*d1) +
  (n1*(κ*L-C)+n*(κ*L1-C1))/2

variable (κ b b1 b2 n n1 n2 Q u u1 d d1 d2 l l1 w w1 w2 H H1 J J1 L L1 W : ℝ)

theorem scalar_transport :
    let C := scalarP κ Q u d d1 l w H
    let M := momentumP κ u d l w w1 J
    let C1 := scalarD κ Q u d d1 l w (2*Q*d) u1 d1 d2 l1 w1 H1
    let M1 := momentumD κ u d l w u1 d1 l1 w1 w2 J1
    let Ut := uRate b b1 b2 n n1 u u1 l l1
    let Dt := dRate b b1 n n1 d d1 w w1
    let D1t := dRateX b b1 b2 n n1 n2 d d1 d2 w w1 w2
    let Lt := lRate κ b b1 n n1 n2 Q u u1 d d1 l l1 L W C
    let Wt := wRate κ b b1 n n1 Q d d1 w w1 L C
    let Ht := n*Q*J1+(2*n1*Q+2*n*Q*d)*J+b*H1+2*b1*H+n*(l*L+w*W)
    scalarD κ Q u d d1 l w (2*Q*(n*w+b*d)) Ut Dt D1t Lt Wt Ht =
      b*C1+2*b1*C+n*Q*M1+(2*n1*Q+2*n*Q*d)*M+n*(l+w)*C := by
  dsimp only [scalarD,scalarP,momentumD,momentumP,uRate,dRate,dRateX,lRate,wRate]
  ring

theorem momentum_transport :
    let C := scalarP κ Q u d d1 l w H
    let M := momentumP κ u d l w w1 J
    let C1 := scalarD κ Q u d d1 l w (2*Q*d) u1 d1 d2 l1 w1 H1
    let M1 := momentumD κ u d l w u1 d1 l1 w1 w2 J1
    let Ut := uRate b b1 b2 n n1 u u1 l l1
    let Dt := dRate b b1 n n1 d d1 w w1
    let Lt := lRate κ b b1 n n1 n2 Q u u1 d d1 l l1 L W C
    let Wt := wRate κ b b1 n n1 Q d d1 w w1 L C
    let W1t := wRateX κ b b1 b2 n n1 n2 Q (2*Q*d) d d1 d2 w w1 w2 L L1 C C1
    let Jt := 2*b1*J+b*J1+n*H1+2*n1*H-n1*L-n*L1+n*(u*L+d*W)
    momentumD κ u d l w Ut Dt Lt Wt W1t Jt = b*M1+2*b1*M+(n1+n*(u+d))*C := by
  dsimp only [scalarD,scalarP,momentumD,momentumP,uRate,dRate,lRate,wRate,wRateX]
  ring

#print axioms scalar_transport
#print axioms momentum_transport

end EMKG.Full.Geometry.Charged.Jets.Planar
