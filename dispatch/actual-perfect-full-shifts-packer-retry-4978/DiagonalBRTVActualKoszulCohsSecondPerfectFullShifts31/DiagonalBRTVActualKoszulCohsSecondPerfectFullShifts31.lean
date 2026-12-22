import HigherReconstruction.DiagonalBRTVExactDrinfeldLiftFullShifts31
import HigherReconstruction.DiagonalBRTVNativePerfectProjectiveShiftLabel31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsDrinfeldLiftShifts31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsProjectiveShiftCycles31

/-! The actual integral projective shift remains in the exact
second perfect full subcategory; the typed general witness combines
only the original shift and its verified label closure. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
variable (Q₁ : ActualKoszulCohsFirstDrinfeldLiftModel31 F)

theorem actualKoszulCohsSecondPerfectFullShifts31 :
    (Q₁.dg.full
      (fun A : Subtype (nativeKoszulPerfectProjectiveLabel31 s) => A.val)).Shifts :=
  TableHomLift31.exactDrinfeldLift_fullShifts_of_labels31
    (L:=actualKoszulFiniteProjectiveCohsTable31 F)
    (P:=nativeKoszulPerfectProjectiveLabel31 s) Q₁
    actualKoszulCohsProjectiveShift31
    (fun A n => nativeKoszulPerfectProjectiveLabel_shift31 s n A.property)
    actualKoszulCohsProjectiveShift_has31

#print axioms actualKoszulCohsSecondPerfectFullShifts31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
