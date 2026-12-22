import HigherReconstruction.DiagonalBRTVActualKoszulCohsFoldLiteralLinear31
import HigherReconstruction.DiagonalBRTVActualKoszulFoldFramedUnit31

/-! Unit preservation for the literal all-degree Fold. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}

theorem actualCohsFoldLiteral_one31 (A : actualKoszulFiniteProjectiveObj31 F) :
    actualCohsFoldLiteralLinear31 A A 0 ((actualKoszulFiniteProjectiveCohsTable31 F).id A) =
      (Z2.literal (algebraMap k (P k I)) F).dg.id (actualCohsFoldLabel31 A) := by
  classical
  apply Subtype.ext
  change foldFramedRaw31 A.property A.property (idHom A.val.base) =
    Z2.raw (algebraMap k (P k I)) ((Z2.literal (algebraMap k (P k I)) F).dg.id (actualCohsFoldLabel31 A))
  exact (foldFramedRaw_id31 A.val A.property).trans
    (Z2.entry_id (algebraMap k (P k I)) (actualCohsFoldLabel31 A)).symm

#print axioms actualCohsFoldLiteral_one31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
