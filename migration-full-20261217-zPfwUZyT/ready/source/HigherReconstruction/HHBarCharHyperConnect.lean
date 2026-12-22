import HigherReconstruction.HHBarCharHyperExchange
import HigherReconstruction.HHBarCharHyperTotal
noncomputable section
namespace HigherReconstruction.Characteristic.K
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary

universe u v w
variable {k : Type u} {I : Type v} {J : Type w} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I}
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
variable {F : P k I} {n : ℤ}
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 125000
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone
variable {T : Finset I}
open FormalCoordinateErasure FormalSeriesPartial

open DiagonalRegularCoefficients
namespace Axis

variable {S U : Finset I} {i : I} {x y : ordinary k I} {p q : ℤ}

namespace Hyper
variable {a r s t : I}
set_option linter.unusedSectionVars false

section Cutdown
variable {R : Type*} [Ring R] {P Q X Y : R}
theorem cutdown (xy : X*Y=P) (yx : Y*X=Q) (p : P*P=P) :
    P*X*(Q*Y)=P ∧ P*(P*X)=P*X ∧ P*X*Q=P*X := by
  have a : X*Q = P*X := by rw [← yx,←mul_assoc,xy]
  have b : P*X*Q = P*X := by rw [mul_assoc,a,←mul_assoc,p]
  exact ⟨by rw [← mul_assoc,b,mul_assoc,xy,p],by rw [← mul_assoc,p],b⟩
end Cutdown

namespace Blocks
variable {y w : J → I} (B : Blocks T b y w)

variable [Fintype J]
theorem connect (s t : J → Bool) :
    ∃ (n m : ℤ) (x z : ordinary k I), n+m=0 ∧ x ∈ good k T n ∧ z ∈ good k T m ∧
      delta (D b) x=0 ∧ delta (D b) z=0 ∧ x*z=B.project s ∧ z*x=B.project t ∧
      B.project s*x=x ∧ x*B.project t=x ∧ B.project t*z=z ∧ z*B.project s=z := by
  obtain ⟨n,m,x,z,e,a,c,d,f,l,r,_⟩ := B.exchange s t Finset.univ
  have A := cutdown l r (B.idem s)
  have C := cutdown r l (B.idem t)
  refine ⟨n,m,B.project s*x,B.project t*z,e,?_,?_,?_,?_ ,A.1,C.1,A.2.1,A.2.2,C.2⟩
  · simpa only [zero_add] using good_mul (B.good_project s) a
  · simpa only [zero_add] using good_mul (B.good_project t) c
  · rw [delta_mul,B.closed,d,zero_mul,mul_zero,zero_add]
  · rw [delta_mul,B.closed,f,zero_mul,mul_zero,zero_add]

#print axioms connect
end Blocks


end Hyper
end Axis
end HigherReconstruction.Characteristic.K
