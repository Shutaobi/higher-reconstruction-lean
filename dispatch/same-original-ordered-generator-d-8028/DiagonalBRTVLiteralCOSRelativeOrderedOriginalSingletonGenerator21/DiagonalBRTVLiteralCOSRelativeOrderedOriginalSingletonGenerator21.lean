import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOrderedPositiveWordCoefficient21
import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeMixedRawAtom21

/-! On a chosen original Hom basis generator the degree-n positive
target coordinate reads the exact raw singleton. The already checked
signed raw unary equation can be used on this representative before
projecting through the same μ. No differential on Q is defined here. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap

variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]
    {m : Ops K S.labels.Label}
    (W : Objectwise S.matrixIncidence S.labels.degree S.unitLabel m)

def relativeOrderedOriginalSingletonAtom21 (i j : Slot.{0}) (n : ℤ) (a : S.rankIdx i j n) :
    relativeOrderedPositiveWordSupport21 S K i j n :=
  relativeOrderedPositiveWordAtom21 S K i j n
    [⟨[relativeRawLetter21 S i j n a],List.cons_ne_nil _ _⟩] (List.cons_ne_nil _ _)
    (by
      change S.matrixIncidence.Path i j [(relativeRawLabelEquiv21 S).symm (relativeRawLetter21 S i j n a)]
      rw [relativeRawLetter_read21]
      exact (relativeMixedRawAtom21 S W i j n a).1)
    (by
      change degree (susp (relativeRawDegreeIndex21 S)) [relativeRawLetter21 S i j n a] + 1 + 0 = n
      rw [add_zero, relativeRawPlacedWeight21 S i j n a])

theorem relativeOrderedOriginalSingletonAtom_raw21 (i j : Slot.{0}) (n : ℤ) (a : S.rankIdx i j n) :
    (rawCobWordCoordinates21 K (relativeRawDegreeIndex21 S)).symm
      (relativeOrderedOriginalSingletonAtom21 S K W i j n a).val =
        bareCobOneBlock21 K [relativeRawLetter21 S i j n a] := by
  apply (rawCobWordCoordinates21 K (relativeRawDegreeIndex21 S)).injective
  rw [AlgEquiv.apply_symm_apply]
  exact (relativeMixedRawAtom21 S W i j n a).2.2.symm

theorem relativeOrderedOriginalSingletonAtom_coeff21 (i j : Slot.{0}) (n : ℤ) (a : S.rankIdx i j n) :
    relativeOrderedPositiveWordCoeff21 S K i j n (relativeOrderedOriginalSingletonAtom21 S K W i j n a) =
      relativeNormalBlockMk21 S K (bareCobOneBlock21 K [relativeRawLetter21 S i j n a]) := by
  rw [relativeOrderedPositiveWordCoeff_raw21, relativeOrderedOriginalSingletonAtom_raw21]

theorem relativeOrderedOriginalSingletonAtom_projectedD21 (i j : Slot.{0}) (n : ℤ) (a : S.rankIdx i j n) :
    relativeNormalBlockMk21 S K (rawCobDifferential21 (relativeRawOps21 S m)
      ((rawCobWordCoordinates21 K (relativeRawDegreeIndex21 S)).symm
        (relativeOrderedOriginalSingletonAtom21 S K W i j n a).val)) = 0 := by
  rw [relativeOrderedOriginalSingletonAtom_raw21, (relativeMixedRawAtom21 S W i j n a).2.1, map_zero]

#print axioms relativeOrderedOriginalSingletonAtom21
#print axioms relativeOrderedOriginalSingletonAtom_raw21
#print axioms relativeOrderedOriginalSingletonAtom_coeff21
#print axioms relativeOrderedOriginalSingletonAtom_projectedD21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
