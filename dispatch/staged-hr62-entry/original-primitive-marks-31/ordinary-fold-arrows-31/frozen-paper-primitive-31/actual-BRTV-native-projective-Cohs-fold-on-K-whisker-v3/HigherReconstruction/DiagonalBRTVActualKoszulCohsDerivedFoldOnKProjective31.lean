import HigherReconstruction.DiagonalBRTVActualKoszulCohsDerivedFoldOnK31
import Mathlib.CategoryTheory.Whiskering

/-! On the actual projective source, the native first quotient Fold has the original localized Fold as its restriction. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh PointRecovery.Morita CategoryTheory
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}

def actualKoszulCohsDerivedFoldOnK_projective31 (a : Affine F) :
    actualKoszulCohsProjectiveComparison31 F ⋙ actualKoszulCohsDerivedFoldOnK31 a ≅
      actualKoszulCohsDerivedFold31 F := by
  let E := actualKoszulCohsProjectiveComparisonEquiv31 a
  let G := actualKoszulCohsDerivedFold31 F
  change E.functor ⋙ (E.inverse ⋙ G) ≅ G
  exact (Functor.associator E.functor E.inverse G).symm ≪≫
    Functor.isoWhiskerRight E.unitIso.symm G ≪≫ Functor.leftUnitor G

#print axioms actualKoszulCohsDerivedFoldOnK_projective31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
