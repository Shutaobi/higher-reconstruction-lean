import HigherReconstruction.DiagonalBRTVActualKoszulCohsProjectiveComparisonEquiv31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsDerivedFold31

/-! Ordinary Fold on the exact first native K quotient, transported along the proved same-object projective comparison. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh PointRecovery.Morita CategoryTheory
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}

def actualKoszulCohsDerivedFoldOnK31 (a : Affine F) :
    derived31 F ⥤ Table.OriginalHZeroObj31 (Z2.literal (algebraMap k (P k I)) F).dg :=
  (actualKoszulCohsProjectiveComparisonEquiv31 a).inverse ⋙ actualKoszulCohsDerivedFold31 F

#print axioms actualKoszulCohsDerivedFoldOnK31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
