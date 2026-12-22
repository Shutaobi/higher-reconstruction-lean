import HigherReconstruction.DiagonalBRTVActualKoszulCohsFoldLiteralLinear31
import HigherReconstruction.DiagonalBRTVActualKoszulFoldFramedRawDiff31

/-! Actual strict Fold on the full Hom complexes, before any localization
claim. The same old literal matrix differential is used. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}

open DiagonalTower (Chain)

theorem actualCohsFoldLiteral_d31 (A B : actualKoszulFiniteProjectiveObj31 F) (n : ℤ)
    (x : ((actualKoszulFiniteProjectiveCohsTable31 F).hom A B).X n) :
    actualCohsFoldLiteralLinear31 A B (n+1)
        (((actualKoszulFiniteProjectiveCohsTable31 F).hom A B).d n x) =
      ((Z2.literal (algebraMap k (P k I)) F).dg.hom
        (actualCohsFoldLabel31 A) (actualCohsFoldLabel31 B)).d n (actualCohsFoldLiteralLinear31 A B n x) := by
  apply Subtype.ext
  change foldFramedRaw31 A.property B.property (delta n x.val) =
    Z2.raw (algebraMap k (P k I)) _
  rw [Z2.entry_d, actualCohsFoldLiteralLinear_read31]
  exact foldFramedRaw_curved_twist31 A.property B.property x.property

def actualCohsFoldLiteralChain31 (A B : actualKoszulFiniteProjectiveObj31 F) :
    Chain ((actualKoszulFiniteProjectiveCohsTable31 F).hom A B)
      ((Z2.literal (algebraMap k (P k I)) F).dg.hom
        (actualCohsFoldLabel31 A) (actualCohsFoldLabel31 B)) where
  app := actualCohsFoldLiteralLinear31 A B
  comm := actualCohsFoldLiteral_d31 A B

#print axioms actualCohsFoldLiteral_d31
#print axioms actualCohsFoldLiteralChain31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
