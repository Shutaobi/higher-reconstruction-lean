import HigherReconstruction.DiagonalBRTVActualKoszulCohsDerivedFoldOnKProjective31

/-! The first K-quotient Fold restricts naturally to the actually inverted functor, through the exact chosen localization projection. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh PointRecovery.Morita CategoryTheory
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}

def actualKoszulCohsDerivedFoldOnK_dataStrict31 (a : Affine F) :
    (actualKoszulCohsStrictInclusion31 F ⋙ q31 F) ⋙ actualKoszulCohsDerivedFoldOnK31 a ≅
      (actualKoszulCohsStrictFoldInversionData31 F).val :=
  Functor.isoWhiskerRight (eqToIso (actualKoszulCohsProjectiveComparison_fac31 F)).symm
      (actualKoszulCohsDerivedFoldOnK31 a) ≪≫
    Functor.associator (actualKoszulCohsProjectiveQ31 F) (actualKoszulCohsProjectiveComparison31 F)
      (actualKoszulCohsDerivedFoldOnK31 a) ≪≫
    Functor.isoWhiskerLeft (actualKoszulCohsProjectiveQ31 F) (actualKoszulCohsDerivedFoldOnK_projective31 a) ≪≫
    eqToIso (actualKoszulCohsDerivedFold_dataFac31 F)

#print axioms actualKoszulCohsDerivedFoldOnK_dataStrict31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
