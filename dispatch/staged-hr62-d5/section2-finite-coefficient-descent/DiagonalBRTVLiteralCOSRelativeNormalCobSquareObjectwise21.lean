import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeRawMinimal21
import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeNormalCobSquare21

/-! On the actual reindexed original table, the relative differential
squares to zero once the same ordinary relation-span descent check is
available. The two inputs retain one original Objectwise table and
one actual quotient; no alternate minimal model is used. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k K : Type} [Field k] [Field K] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T)

theorem relativeNormalCobDifferential_square_ofObjectwise21 {m : Ops K S.labels.Label}
    (st : Objectwise S.matrixIncidence S.labels.degree S.unitLabel m)
    (hd : relativeNormalRelationSpan21 S K ≤ LinearMap.ker (relativeProjectedRawDLinear21 S K m)) :
    (relativeNormalCobDifferential21 S K hd).comp (relativeNormalCobDifferential21 S K hd) = 0 :=
  relativeNormalCobDifferential_square21 S K hd (relativeRawOps_minimal21 S st)

#print axioms relativeNormalCobDifferential_square_ofObjectwise21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
