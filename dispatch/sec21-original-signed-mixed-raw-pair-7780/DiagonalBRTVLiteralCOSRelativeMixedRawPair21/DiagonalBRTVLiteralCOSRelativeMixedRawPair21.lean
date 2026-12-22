import HigherReconstruction.DiagonalBRTVLiteralCOSRawOrderedPairDifferential21
import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeRawShiftLabels21

/-! The two opposite ordered mixed singleton blocks compose at the
literal shared slot. Supplied data are the original reindexed table
and its existing objectwise validity, not an extra crossed map. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k K : Type} [Field k] [Field K] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T)

theorem relativeRawOppositePair21 {m : Ops K S.labels.Label}
    (st : Objectwise S.matrixIncidence S.labels.degree S.unitLabel m)
    (i j : Slot.{0}) (p q : ℤ) (a : S.rankIdx i j p) (b : S.rankIdx j i q) :
    let x := relativeRawLetter21 S i j p a
    let y := relativeRawLetter21 S j i q b
    S.matrixIncidence.Path i i [S.place i j p a, S.place j i q b] ∧
      rawCobDifferential21 (relativeRawOps21 S m) (bareCobOneBlock21 K [x,y]) =
        bareCobOneBlockLinear21 K (letter (relativeRawOps21 S m [x,y])) -
          koszulSign K (p-1) • (bareCobOneBlock21 K [x] * bareCobOneBlock21 K [y]) := by
  exact ⟨.cons rfl rfl (.cons rfl rfl (.nil i)),
    rawCobOrderedPairDifferential21 (relativeRawOps21 S m) _ _
      (relativeRawOps_unary21 S st _) (relativeRawOps_unary21 S st _)⟩

#print axioms relativeRawOppositePair21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
