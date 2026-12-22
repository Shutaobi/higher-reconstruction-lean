import HigherReconstruction.DiagonalBRTVFibreCoextendNativeGoodShiftAdjacent31
import HigherReconstruction.DiagonalTowerComplex

/-! Assemble the already specified adjacent-index data in the original
integer Cochain, with the same R actions and good bottom. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian DiagonalTower
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I}
local notation "S" => P k I

def actualFibreQuotientHomGoodShiftCochain31 (s : Fibre k R F) (J : Cochain.{u,u} S) :
    Cochain.{u,u} R where
  X i := actualFibreQuotientHomGoodShiftTerm31 s J i
  group i := inferInstanceAs (AddCommGroup (actualFibreQuotientHomGoodShiftTerm31 s J i))
  module i := inferInstanceAs (Module R (actualFibreQuotientHomGoodShiftTerm31 s J i))
  d := actualFibreQuotientHomGoodShiftAdjacentD31 s J
  dd := actualFibreQuotientHomGoodShiftAdjacentD_sq31 s J

theorem actualFibreQuotientHomGoodShiftCochain_X_zero31 (s : Fibre k R F) (J : Cochain.{u,u} S) :
    (actualFibreQuotientHomGoodShiftCochain31 s J).X 0 =
      actualFibreQuotientHomDegreeOneCokernel31 s J := rfl

theorem actualFibreQuotientHomGoodShiftCochain_X_pos31 (s : Fibre k R F) (J : Cochain.{u,u} S)
    (j : ℕ) :
    (actualFibreQuotientHomGoodShiftCochain31 s J).X (Int.ofNat (j+1)) =
      (actualFibreQuotientHomCochain31 s J).X (Int.ofNat (j+1)+1) := rfl

theorem actualFibreQuotientHomGoodShiftCochain_X_neg31 (s : Fibre k R F) (J : Cochain.{u,u} S)
    (j : ℕ) :
    (actualFibreQuotientHomGoodShiftCochain31 s J).X (Int.negSucc j) =
      (FiniteQuotient.ExtTest.actualInjectiveTowerZeroObject31 R).V := rfl

theorem actualFibreQuotientHomGoodShiftCochain_d_zero31 (s : Fibre k R F) (J : Cochain.{u,u} S) :
    (actualFibreQuotientHomGoodShiftCochain31 s J).d 0 =
      actualFibreQuotientHomGoodShiftDZero31 s J :=
  actualFibreQuotientHomGoodShiftAdjacentD_zero31 s J

theorem actualFibreQuotientHomGoodShiftCochain_d_pos31 (s : Fibre k R F) (J : Cochain.{u,u} S)
    (j : ℕ) :
    (actualFibreQuotientHomGoodShiftCochain31 s J).d (Int.ofNat (j+1)) =
      (actualFibreQuotientHomCochain31 s J).d (Int.ofNat (j+1)+1) :=
  actualFibreQuotientHomGoodShiftAdjacentD_pos31 s J j

#print axioms actualFibreQuotientHomGoodShiftCochain31
#print axioms actualFibreQuotientHomGoodShiftCochain_X_zero31
#print axioms actualFibreQuotientHomGoodShiftCochain_X_pos31
#print axioms actualFibreQuotientHomGoodShiftCochain_X_neg31
#print axioms actualFibreQuotientHomGoodShiftCochain_d_zero31
#print axioms actualFibreQuotientHomGoodShiftCochain_d_pos31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
