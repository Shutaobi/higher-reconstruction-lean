import HigherReconstruction.DiagonalBRTVActualKoszulCohsProjectiveConeShift31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsShiftOutSigned31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsShiftInSigned31
import HigherReconstruction.DiagonalBRTVNativeBoundedShiftCompose31
import HigherReconstruction.DiagonalBRTVAdmitShift

/-! The exact shifts of the original projective Cohs Table, witnessed by the two signed and closed degree-displaced identity arrows with both actual strict products. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] {F : P k I}

open DiagonalClasses (cls)

def actualKoszulCohsProjectiveShiftOut31 (A : actualKoszulFiniteProjectiveObj31 F) (n : ℤ) :
    (actualKoszulFiniteProjectiveCohsTable31 F).ZMap (actualKoszulCohsProjectiveShift31 A n) A n :=
  ⟨⟨nativeShiftOut31 A.val.base n,actualKoszulCohsShiftOut_mem31 A.val n⟩,
    Subtype.ext (nativeShiftOut31_closed A.val.base n)⟩

def actualKoszulCohsProjectiveShiftIn31 (A : actualKoszulFiniteProjectiveObj31 F) (n : ℤ) :
    (actualKoszulFiniteProjectiveCohsTable31 F).ZMap A (actualKoszulCohsProjectiveShift31 A n) (-n) :=
  ⟨⟨nativeShiftIn31 A.val.base n,actualKoszulCohsShiftIn_mem31 A.val n⟩,
    Subtype.ext (nativeShiftIn31_closed A.val.base n)⟩

theorem actualKoszulCohsProjectiveShift_has31 (A : actualKoszulFiniteProjectiveObj31 F) (n : ℤ) :
    (actualKoszulFiniteProjectiveCohsTable31 F).Shift (actualKoszulCohsProjectiveShift31 A n) A n := by
  let T := actualKoszulFiniteProjectiveCohsTable31 F
  let Y := actualKoszulCohsProjectiveShift31 A n
  let a := actualKoszulCohsProjectiveShiftOut31 A n
  let b := actualKoszulCohsProjectiveShiftIn31 A n
  refine ⟨cls (T.hom Y A) n a,cls (T.hom A Y) (-n) b,?_,?_⟩
  · have h : T.m (neg_add_cancel n) b.val a.val = T.id Y := by
      apply Subtype.ext
      change (actualCohsTableComp31 (A:=Y.val) (B:=A.val) (C:=Y.val) (neg_add_cancel n)
        b.val a.val).val = idHom Y.val.base
      rw [actualCohsTableComp_read31]
      exact nativeShiftIn_after_Out31 A.val.base n
    exact (T.comp_cls (neg_add_cancel n) b a).trans
      (congrArg (cls (T.hom Y Y) 0) (Subtype.ext h))
  · have h : T.m (add_neg_cancel n) a.val b.val = T.id A := by
      apply Subtype.ext
      change (actualCohsTableComp31 (A:=A.val) (B:=Y.val) (C:=A.val) (add_neg_cancel n)
        a.val b.val).val = idHom A.val.base
      rw [actualCohsTableComp_read31]
      exact nativeShiftOut_after_In31 A.val.base n
    exact (T.comp_cls (add_neg_cancel n) a b).trans
      (congrArg (cls (T.hom A A) 0) (Subtype.ext h))

theorem actualKoszulCohsProjectiveShifts31 :
    (actualKoszulFiniteProjectiveCohsTable31 F).Shifts :=
  fun A n => ⟨actualKoszulCohsProjectiveShift31 A n,actualKoszulCohsProjectiveShift_has31 A n⟩

#print axioms actualKoszulCohsProjectiveShiftOut31
#print axioms actualKoszulCohsProjectiveShiftIn31
#print axioms actualKoszulCohsProjectiveShift_has31
#print axioms actualKoszulCohsProjectiveShifts31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
