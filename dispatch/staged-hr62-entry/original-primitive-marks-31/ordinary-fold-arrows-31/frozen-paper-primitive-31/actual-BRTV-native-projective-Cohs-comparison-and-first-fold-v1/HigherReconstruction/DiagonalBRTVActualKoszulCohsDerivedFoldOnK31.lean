import HigherReconstruction.DiagonalBRTVActualKoszulCohsProjectiveComparisonEquiv31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsDerivedFold31

/-! Ordinary Fold on the true first native K quotient. Its restriction
is the exact same folded strict map on all bounded projective objects,
with proved functor naturality rather than a status-by-object claim. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh PointRecovery.Morita CategoryTheory
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}

def actualKoszulCohsDerivedFoldOnK31 (a : Affine F) :
    derived31 F ⥤ Table.OriginalHZeroObj31 (Z2.literal (algebraMap k (P k I)) F).dg :=
  (actualKoszulCohsProjectiveComparisonEquiv31 a).inverse ⋙ actualKoszulCohsDerivedFold31 F

def actualKoszulCohsDerivedFoldOnK_projective31 (a : Affine F) :
    actualKoszulCohsProjectiveComparison31 F ⋙ actualKoszulCohsDerivedFoldOnK31 a ≅
      actualKoszulCohsDerivedFold31 F := by
  let E := actualKoszulCohsProjectiveComparisonEquiv31 a
  let G := actualKoszulCohsDerivedFold31 F
  change E.functor ⋙ (E.inverse ⋙ G) ≅ G
  exact (Functor.associator E.functor E.inverse G).symm ≪≫
    isoWhiskerRight E.unitIso.symm G ≪≫ Functor.leftUnitor G

def actualKoszulCohsDerivedFoldOnK_strict31 (a : Affine F) :
    (actualKoszulCohsStrictInclusion31 F ⋙ q31 F) ⋙ actualKoszulCohsDerivedFoldOnK31 a ≅
      actualKoszulCohsStrictFold31 F :=
  isoWhiskerRight (eqToIso (actualKoszulCohsProjectiveComparison_fac31 F)).symm
      (actualKoszulCohsDerivedFoldOnK31 a) ≪≫
    Functor.associator (actualKoszulCohsProjectiveQ31 F) (actualKoszulCohsProjectiveComparison31 F)
      (actualKoszulCohsDerivedFoldOnK31 a) ≪≫
    isoWhiskerLeft (actualKoszulCohsProjectiveQ31 F) (actualKoszulCohsDerivedFoldOnK_projective31 a) ≪≫
    eqToIso (actualKoszulCohsDerivedFold_fac31 F)

#print axioms actualKoszulCohsDerivedFoldOnK31
#print axioms actualKoszulCohsDerivedFoldOnK_projective31
#print axioms actualKoszulCohsDerivedFoldOnK_strict31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
