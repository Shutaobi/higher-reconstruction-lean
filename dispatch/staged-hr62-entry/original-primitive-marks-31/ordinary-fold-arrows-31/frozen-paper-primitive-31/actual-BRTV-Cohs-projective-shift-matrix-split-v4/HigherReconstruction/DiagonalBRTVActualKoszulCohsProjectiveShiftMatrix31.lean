import HigherReconstruction.DiagonalBRTVActualKoszulCohsProjectiveShiftCycleInputs31
import HigherReconstruction.DiagonalBRTVShiftCycleMatrix31
import HigherReconstruction.DiagonalBRTVNativeBoundedShiftCompose31

/-! The two strict shift cycle products are the actual native identities in the same Cohs table, prior to passing to classes. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] {F : P k I}

def actualKoszulCohsProjectiveShiftMatrix31 (A : actualKoszulFiniteProjectiveObj31 F) (n : ℤ) :
    Table.ShiftCycleMatrix31 (actualKoszulFiniteProjectiveCohsTable31 F) (actualKoszulCohsProjectiveShift31 A n) A n := by
  let Y := actualKoszulCohsProjectiveShift31 A n
  let a := actualKoszulCohsProjectiveShiftOut31 A n
  let b := actualKoszulCohsProjectiveShiftIn31 A n
  refine ⟨a,b,?_,?_⟩
  · apply Subtype.ext
    change (actualCohsTableComp31 (A:=Y.val) (B:=A.val) (C:=Y.val) (neg_add_cancel n)
      b.val a.val).val = idHom Y.val.base
    rw [actualCohsTableComp_read31]
    exact nativeShiftIn_after_Out31 A.val.base n
  · apply Subtype.ext
    change (actualCohsTableComp31 (A:=A.val) (B:=Y.val) (C:=A.val) (add_neg_cancel n)
      a.val b.val).val = idHom A.val.base
    rw [actualCohsTableComp_read31]
    exact nativeShiftOut_after_In31 A.val.base n

#print axioms actualKoszulCohsProjectiveShiftMatrix31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
