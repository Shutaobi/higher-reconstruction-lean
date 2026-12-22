import HigherReconstruction.DiagonalBRTVActualKoszulCohsProjectiveConeShift31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsShiftOutSigned31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsShiftInSigned31

/-! The verified closed degree-displaced identities on the actual projective Cohs objects, without a hidden class induction. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] {F : P k I}

def actualKoszulCohsProjectiveShiftOut31 (A : actualKoszulFiniteProjectiveObj31 F) (n : ℤ) :
    (actualKoszulFiniteProjectiveCohsTable31 F).ZMap (actualKoszulCohsProjectiveShift31 A n) A n :=
  ⟨⟨nativeShiftOut31 A.val.base n,actualKoszulCohsShiftOut_mem31 A.val n⟩,
    Subtype.ext (nativeShiftOut31_closed A.val.base n)⟩

def actualKoszulCohsProjectiveShiftIn31 (A : actualKoszulFiniteProjectiveObj31 F) (n : ℤ) :
    (actualKoszulFiniteProjectiveCohsTable31 F).ZMap A (actualKoszulCohsProjectiveShift31 A n) (-n) :=
  ⟨⟨nativeShiftIn31 A.val.base n,actualKoszulCohsShiftIn_mem31 A.val n⟩,
    Subtype.ext (nativeShiftIn31_closed A.val.base n)⟩

#print axioms actualKoszulCohsProjectiveShiftOut31
#print axioms actualKoszulCohsProjectiveShiftIn31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
