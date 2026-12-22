import HigherReconstruction.DiagonalBRTVActualKoszulCohsShiftOutSigned31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsShiftInSigned31
import HigherReconstruction.DiagonalBRTVShiftCycleMatrix31
import HigherReconstruction.DiagonalBRTVNativeBoundedShiftCompose31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsTable31

/-! Actual signed shifts on every bounded strict K-module, not merely on the
termwise projective subcategory. Use the actual two inverse matrices. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] {F : P k I}

def nativeAllKoszulShiftOut31 (A : KoszulBounded31 F) (n : ℤ) :
    (actualKoszulCohsTable31 F).ZMap (nativeKoszulShift31 A n) A n :=
  ⟨⟨nativeShiftOut31 A.base n,actualKoszulCohsShiftOut_mem31 A n⟩,
    Subtype.ext (nativeShiftOut31_closed A.base n)⟩

def nativeAllKoszulShiftIn31 (A : KoszulBounded31 F) (n : ℤ) :
    (actualKoszulCohsTable31 F).ZMap A (nativeKoszulShift31 A n) (-n) :=
  ⟨⟨nativeShiftIn31 A.base n,actualKoszulCohsShiftIn_mem31 A n⟩,
    Subtype.ext (nativeShiftIn31_closed A.base n)⟩

def nativeAllKoszulShiftMatrix31 (A : KoszulBounded31 F) (n : ℤ) :
    Table.ShiftCycleMatrix31 (actualKoszulCohsTable31 F) (nativeKoszulShift31 A n) A n := by
  let Y := nativeKoszulShift31 A n
  let a := nativeAllKoszulShiftOut31 A n
  let b := nativeAllKoszulShiftIn31 A n
  refine ⟨a,b,?_,?_⟩
  · apply Subtype.ext
    change (actualCohsTableComp31 (A:=Y) (B:=A) (C:=Y) (neg_add_cancel n)
      b.val a.val).val = idHom Y.base
    rw [actualCohsTableComp_read31]
    exact nativeShiftIn_after_Out31 A.base n
  · apply Subtype.ext
    change (actualCohsTableComp31 (A:=A) (B:=Y) (C:=A) (add_neg_cancel n)
      a.val b.val).val = idHom A.base
    rw [actualCohsTableComp_read31]
    exact nativeShiftOut_after_In31 A.base n

theorem nativeAllKoszulShifts31 : (actualKoszulCohsTable31 F).Shifts :=
  fun A n => ⟨nativeKoszulShift31 A n,(nativeAllKoszulShiftMatrix31 A n).hasShift⟩

#print axioms nativeAllKoszulShiftOut31
#print axioms nativeAllKoszulShiftIn31
#print axioms nativeAllKoszulShiftMatrix31
#print axioms nativeAllKoszulShifts31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
