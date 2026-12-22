import HigherReconstruction.DiagonalBRTVActualKoszulCohsDerivedFoldOnKDataStrict31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsDerivedFoldLiteralFac31

/-! The same first K-quotient functor on strict projective objects and arrows is the literal Fold, via its proved exact inversion data readback. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh PointRecovery.Morita CategoryTheory
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}

def actualKoszulCohsDerivedFoldOnK_strict31 (a : Affine F) :
    (actualKoszulCohsStrictInclusion31 F ⋙ q31 F) ⋙ actualKoszulCohsDerivedFoldOnK31 a ≅
      actualKoszulCohsStrictFold31 F :=
  actualKoszulCohsDerivedFoldOnK_dataStrict31 a ≪≫
    eqToIso (actualKoszulCohsStrictFoldInversionData_val31 F)

#print axioms actualKoszulCohsDerivedFoldOnK_strict31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
