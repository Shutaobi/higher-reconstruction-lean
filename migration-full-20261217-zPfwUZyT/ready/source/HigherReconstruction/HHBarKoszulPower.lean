import HigherReconstruction.HHBarKoszulRaw
noncomputable section
namespace HigherReconstruction.Characteristic.K
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone
open FormalCoordinateErasure FormalSeriesPartial DiagonalRegularCoefficients
open Axis.Hyper
namespace HExt

universe u v w
variable {k : Type u} {I : Type v} {J : Type w} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I} {F : P k I} {n p q : ℤ}
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 125000
set_option linter.unusedSectionVars false
variable {R : Type*} [CommRing R]


open Axis Axis.Residual DiagonalEnriched
open HigherReconstruction.BarCoderivation (koszulSign)
open HigherReconstruction.BarTriangular (Letters Words word expand)
open HigherReconstruction.HHBarMap (unary unary_single)
open HigherReconstruction.Characteristic.Unfold (Parity Fiber Bucket)
namespace KoszulModel
variable {d : Bool} {x y : ordinary k I}
set_option maxRecDepth 3500
/-! Powers of the *actual* square generator. Parity of y controls the
sign for moving q^i across y. Both exponents can be negative. -/

def powQ (i : ℤ) (x : ordinary k I) : Square.Flat k I :=
  if i%2=0 then (uPow k I (i/2) • x,0) else (0,uPow k I (i/2) • x)

theorem powQ_add (i : ℤ) (x y : ordinary k I) :
    powQ i (x+y) = powQ i x + powQ i y := by
  unfold powQ
  split <;> simp [smul_add]

theorem powQ_smul (a : k) (i : ℤ) (x : ordinary k I) :
    powQ i (a • x) = a • powQ i x := by
  unfold powQ
  split <;> apply Prod.ext <;>
    simp [Axis.coeff_smul,smul_comm (uPow k I (i/2)) (parameter I a)]

theorem powQ_even (i j : ℤ) (hi : i%2=0) (x y : ordinary k I) :
    Square.product (powQ i x) (powQ j y) = powQ (i+j) (x*y) := by
  have ht : (i+j)/2 = i/2 + j/2 := by omega
  have hm : (i+j)%2 = j%2 := by omega
  by_cases e : j%2=0 <;>
    simp [powQ,hi,hm,e,ht,Square.product,period_smul] <;> rw [add_comm (j/2) (i/2)]

theorem powQ_odd (i j : ℤ) (hi : i%2≠0) (x y : ordinary k I) :
    Square.product (powQ i x) (powQ j y) = powQ (i+j) (x*parity y) := by
  by_cases e : j%2=0
  · have ht : (i+j)/2 = i/2 + j/2 := by omega
    have hm : (i+j)%2 ≠ 0 := by omega
    simp [powQ,hi,hm,e,ht,Square.product,period_smul]
    rw [add_comm (j/2) (i/2)]
  · have ht : (i+j)/2 = 1 + (i/2+j/2) := by omega
    have hm : (i+j)%2 = 0 := by omega
    simp [powQ,hi,hm,e,ht,Square.product,period_smul]
    rw [add_comm (j/2) (i/2)]

theorem powQ_mul (i j : ℤ) (x : ordinary k I) (hy : wt n y) :
    Square.product (powQ i x) (powQ j y) = koszulSign k (i*n) • powQ (i+j) (x*y) := by
  by_cases hi : i%2=0
  · rw [powQ_even i j hi,koszulSign,Int.mul_emod,hi,zero_mul,Int.zero_emod,if_pos rfl,one_smul]
  · rw [powQ_odd i j hi,parity_twist n y hy,twist,koszulSign,Int.mul_emod,
      show i%2=1 by omega,one_mul,Int.emod_emod]
    split
    · exact (one_smul k _).symm
    · rw [← powQ_smul,neg_one_smul k (x*y),Point.mulneg]

#print axioms powQ_mul
end KoszulModel
end HExt
end HigherReconstruction.Characteristic.K
