import HigherReconstruction.HHBarKoszulSmith
import HigherReconstruction.DiagonalSupertrace
import HigherReconstruction.DiagonalExteriorOperators
import HigherReconstruction.LaurentEvaluateOne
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
/-! Evaluate the Laurent period u=1 literally. The resulting operators
are the full endomorphism algebra of the finite exterior module over
the *formal power series ring*, not its closed-point specialization. -/
open LaurentEvaluateOne ExteriorCoordinates

abbrev Plain (k I : Type*) [Field k] := DiagonalOrdinary.E (P k I) I

scoped instance (priority := high) plainK (k I : Type*) [Field k] :
    Module k (Plain k I) :=
  Module.compHom _ (MvPowerSeries.C : k →+* P k I)

theorem plain_smul (a : k) (x : Plain k I) : a • x = (MvPowerSeries.C a : P k I) • x := rfl

def atOne (k I : Type*) [Field k] : Target k I →+* P k I :=
  (evalOne (P k I)).toRingHom

@[simp] theorem atOne_single (i : ℤ) (a : P k I) :
    atOne k I (AddMonoidAlgebra.single i a) = a := evalOne_single _ _ _

def lower (k I : Type*) [Field k] [Fintype I] : ordinary k I →+* Plain k I :=
  changeRing I (atOne k I)

theorem lower_scale (a : k) (x : ordinary k I) :
    lower k I (a • x) = a • lower k I x := by
  rw [Axis.coeff_smul,plain_smul,lower,change_smul]
  exact congrArg (fun t : P k I => t • changeRing I (atOne k I) x)
    (atOne_single 0 (MvPowerSeries.C a))

theorem lower_u (i : ℤ) (x : ordinary k I) :
    lower k I (uPow k I i • x) = lower k I x := by
  rw [lower,change_smul,uPow,atOne_single,one_smul]

def plainD (b : I → P k I) : Plain k I :=
  factorization (rowAll (fun i : I => (X i : P k I))) b

theorem lower_D (b : I → P k I) : lower k I (D b) = plainD b := by
  simp only [lower,DiagonalOrdinary.D,change_factorization,atOne_single,plainD]

theorem plainD_square (hb : Splits F b) :
    plainD b * plainD b = CompletedDiagonalOperators.scalar F := by
  rw [← lower_D, ← map_mul,D_square b hb,lower,change_scalar,atOne_single]

theorem lower_delta (b : I → P k I) (x : ordinary k I) :
    lower k I (delta (D b) x) = delta (plainD b) (lower k I x) := by
  rw [CompletedDiagonalOperators.delta_apply,map_sub,map_mul,map_mul,lower_D,CompletedDiagonalOperators.delta_apply,lower,change_parity]

theorem lower_parity (hx : wt n x) :
    parity (lower k I x) = twist n (lower k I x) := by
  rw [lower,← change_parity,parity_twist n x hx,twist_map]

#print axioms lower_D
#print axioms plainD_square
#print axioms lower_delta
#print axioms lower_parity
end KoszulModel
end HExt
end HigherReconstruction.Characteristic.K
