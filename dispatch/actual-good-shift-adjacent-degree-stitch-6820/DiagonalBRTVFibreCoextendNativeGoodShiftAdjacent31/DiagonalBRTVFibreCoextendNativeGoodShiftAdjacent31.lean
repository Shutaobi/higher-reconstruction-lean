import HigherReconstruction.DiagonalBRTVFibreCoextendNativeGoodShiftLowMaps31
import HigherReconstruction.DiagonalBRTVOrdinaryInjectiveTowerCapData31

/-! The terms and adjacent differential of the same original good
shift. Degree zero uses the pre-existing quotient; positive terms
and arrows are the original unsigned reindexing. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian DiagonalTower
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I}
local notation "S" => P k I

def actualFibreQuotientHomGoodShiftTerm31 (s : Fibre k R F) (J : Cochain.{u,u} S) :
    ℤ → ModuleCat.{u} R
  | .ofNat 0 => ModuleCat.of R (actualFibreQuotientHomDegreeOneCokernel31 s J)
  | .ofNat (.succ j) => ModuleCat.of R
      ((actualFibreQuotientHomCochain31 s J).X (Int.ofNat (j+1)+1))
  | .negSucc _ => ModuleCat.of R (FiniteQuotient.ExtTest.actualInjectiveTowerZeroObject31 R).V

def actualFibreQuotientHomGoodShiftAdjacentD31 (s : Fibre k R F) (J : Cochain.{u,u} S)
    (i : ℤ) : actualFibreQuotientHomGoodShiftTerm31 s J i →ₗ[R]
      actualFibreQuotientHomGoodShiftTerm31 s J (i+1) := by
  cases i with
  | ofNat j =>
    cases j with
    | zero => exact actualFibreQuotientHomGoodShiftDZero31 s J
    | succ j => exact (actualFibreQuotientHomCochain31 s J).d (Int.ofNat (j+1)+1)
  | negSucc _ => exact 0

theorem actualFibreQuotientHomGoodShiftAdjacentD_zero31 (s : Fibre k R F) (J : Cochain.{u,u} S) :
    actualFibreQuotientHomGoodShiftAdjacentD31 s J 0 =
      actualFibreQuotientHomGoodShiftDZero31 s J := rfl

theorem actualFibreQuotientHomGoodShiftAdjacentD_pos31 (s : Fibre k R F) (J : Cochain.{u,u} S)
    (j : ℕ) :
    actualFibreQuotientHomGoodShiftAdjacentD31 s J (Int.ofNat (j+1)) =
      (actualFibreQuotientHomCochain31 s J).d (Int.ofNat (j+1)+1) := rfl

theorem actualFibreQuotientHomGoodShiftAdjacentD_sq31 (s : Fibre k R F) (J : Cochain.{u,u} S)
    (i : ℤ) (x : actualFibreQuotientHomGoodShiftTerm31 s J i) :
    actualFibreQuotientHomGoodShiftAdjacentD31 s J (i+1)
      (actualFibreQuotientHomGoodShiftAdjacentD31 s J i x) = 0 := by
  cases i with
  | ofNat j =>
    cases j with
    | zero => exact actualFibreQuotientHomGoodShiftLow_sq31 s J x
    | succ j => exact (actualFibreQuotientHomCochain31 s J).dd (Int.ofNat (j+1)+1) x
  | negSucc j =>
    change actualFibreQuotientHomGoodShiftAdjacentD31 s J (Int.negSucc j+1) 0 = 0
    exact map_zero _

#print axioms actualFibreQuotientHomGoodShiftAdjacentD_zero31
#print axioms actualFibreQuotientHomGoodShiftAdjacentD_pos31
#print axioms actualFibreQuotientHomGoodShiftAdjacentD_sq31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
