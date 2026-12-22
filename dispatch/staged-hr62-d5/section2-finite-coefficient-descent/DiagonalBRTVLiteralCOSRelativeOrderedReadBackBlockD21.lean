import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeNormalCobDifferential21
import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeNormalDSpanActual21
import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOrderedQuotientReadBack21
import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOrderedRawRelationWordReads21

/-! On one accepted actual block atom, differentiating its original
ordered readback gives precisely μ of the real raw derivative of
that block. This is a generator equation on the given native
differential, not a chain proof for an abstract graded equivalence. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k K : Type} [Field k] [Field K] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T)

theorem relativeCOSOrderedQuotientReadBack_blockD21 {m : Ops K S.labels.Label}
    (st : Objectwise S.matrixIncidence S.labels.degree S.unitLabel m)
    (i j : Slot.{0}) (n : ℤ) (b : NonemptyBlock21 (relativeRawDegreeIndex21 S))
    (hp : S.matrixIncidence.Path i j (([b].map (relativeOldBlock21 S)).flatten))
    (hn : rawCobBlockWeight21 [b] = n) :
    relativeNormalCobDifferential21 S K (relativeProjectedRawD_originalSpan21 S K st)
      (relativeCOSOrderedQuotientReadBack21 S K i j n
        ((relativeCOSOrderedKernelSpan21 S K i j n).mkQ
          (relativeOrderedPositiveWordAtom21 S K i j n [b] (List.cons_ne_nil _ _) hp hn))).val =
      relativeNormalBlockMk21 S K (rawCobDifferential21 (relativeRawOps21 S m) (bareBlock21 K b)) := by
  rw [relativeCOSOrderedQuotientReadBack_mk21, relativeCOSOrderedPositiveReadBack_atom21,
    relativeCOSRawOrdinaryWord_single21 S K b]
  exact relativeNormalCobDifferential_mk21 S K
    (relativeProjectedRawD_originalSpan21 S K st) (bareBlock21 K b)

#print axioms relativeCOSOrderedQuotientReadBack_blockD21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
