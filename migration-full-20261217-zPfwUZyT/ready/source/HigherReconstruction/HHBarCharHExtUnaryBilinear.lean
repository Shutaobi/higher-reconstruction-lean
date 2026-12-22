import HigherReconstruction.HHBarCharHExtUnaryFormula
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

open Intrinsic
namespace Unary
universe w'
variable {X Y : Type*} [Ring X] [Ring Y] [Module k X] [Module k Y]
    {a b c : ℕ} {x y z : X}
set_option linter.unusedSectionVars false
open Clifford

theorem sign_scalar (a : k) (x : Exterior k I) :
    KoszulWick.sign (a • x) = a • KoszulWick.sign x := by
  rw [← IsScalarTower.algebraMap_smul (Periodic k) a x,map_smul,
    IsScalarTower.algebraMap_smul]

theorem move (r : Periodic k) (a : k) (x : Exterior k I) :
    r • a • x = a • r • x := by
  rw [← IsScalarTower.algebraMap_smul (Periodic k) a x,
    ← IsScalarTower.algebraMap_smul (Periodic k) a (r • x),smul_comm]

instance cliffTower : IsScalarTower k (Clifford k I) (Clifford k I) where
  smul_assoc a x y := by
    change (a • x)*y = a • (x*y)
    apply Clifford.ext
    · rw [fst_mul,fst_smul,snd_smul,fst_smul,fst_mul,smul_mul_assoc,smul_mul_assoc,move,smul_add]
    · rw [snd_mul,fst_smul,snd_smul,snd_smul,snd_mul,smul_mul_assoc,smul_mul_assoc,smul_add]

instance cliffComm : SMulCommClass k (Clifford k I) (Clifford k I) where
  smul_comm a x y := by
    change a • (x*y) = x*(a • y)
    apply Clifford.ext
    · rw [fst_smul,fst_mul,fst_mul,fst_smul,snd_smul,sign_scalar,mul_smul_comm,mul_smul_comm,
        move,smul_add]
    · rw [snd_smul,snd_mul,snd_mul,snd_smul,fst_smul,sign_scalar,mul_smul_comm,mul_smul_comm,
        smul_add]

#print axioms cliffTower
#print axioms cliffComm
end Unary
end HExt
end HigherReconstruction.Characteristic.K
