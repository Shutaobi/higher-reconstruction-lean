import HigherReconstruction.DiagonalPositiveLocal
import HigherReconstruction.DiagonalAbsoluteKoszul
import Mathlib.Algebra.Ring.TransferInstance

/-!
# HH⁰ with its actual composition law, viewed as a commutative ring

The wrapper prevents accidental changes to global ring instances on
cohomology subquotients. The readback lemmas show exactly that its
addition, multiplication and unit are addition of classes, composition,
and the identity class, independently defined in the HH resolution.
-/
namespace HigherReconstruction.DiagonalOrdinary
noncomputable section
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar
open scoped Classical
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I]
open DiagonalTower DiagonalRight DiagonalPhi
open DiagonalTensor
open DiagonalDGA DiagonalEnriched DiagonalComparison DiagonalClasses DiagonalEnd DiagonalResidue
variable [CharZero k] {F : P k I} {b : I → P k I} (hb : Splits F b)
open DiagonalZero DiagonalForms
variable {R : Resolution (regularL hb)} {U : Resolution ((dgAlpha hb).res R.J)}
variable [DecidableEq I] (a : KoszulResult hb R U)

structure HHZero (a : KoszulResult hb R U) where
  val : HH hb (hochschildResolution hb R U) 0

def identify : HHZero hb a ≃ A F where
  toFun x := (a.equiv 0).symm x.val
  invFun c := ⟨a.equiv 0 c⟩
  left_inv x := congrArg HHZero.mk ((a.equiv 0).apply_symm_apply x.val)
  right_inv c := (a.equiv 0).symm_apply_apply c

instance ringHH : CommRing (HHZero hb a) := (identify hb a).commRing

def identifyRing : HHZero hb a ≃+* A F := (identify hb a).ringEquiv

set_option synthInstance.maxHeartbeats 125000 in
set_option maxHeartbeats 680000 in
theorem val_add (x y : HHZero hb a) : (x+y).val = x.val+y.val := by
  change a.equiv 0 ((a.equiv 0).symm x.val + (a.equiv 0).symm y.val) = _
  rw [map_add,AddEquiv.apply_symm_apply,AddEquiv.apply_symm_apply]

theorem val_mul (x y : HHZero hb a) : (x*y).val = mult x.val y.val := by
  change a.equiv (0+0) (exterior F (n:=0) (m:=0) ((a.equiv 0).symm x.val)
    ((a.equiv 0).symm y.val)) = _
  rw [a.product,AddEquiv.apply_symm_apply,AddEquiv.apply_symm_apply]

theorem val_one : (1 : HHZero hb a).val = idClass U.J := a.one

set_option synthInstance.maxHeartbeats 125000 in
set_option maxHeartbeats 680000 in
theorem val_zero : (0 : HHZero hb a).val = 0 := map_zero (a.equiv 0)

#print axioms identifyRing
#print axioms val_mul
#print axioms val_one
end
end HigherReconstruction.DiagonalOrdinary
