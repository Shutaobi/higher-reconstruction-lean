import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeProjectedInsertionCorner21
import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeProjectedSplitCorner21

/-! On the same actual composable block, the projected derivative is
the original insertion sum minus the original split sum. Both sums
have the same two old endpoint absorptions, so subtraction preserves
them. This is the path-block check only, not a new quotient model. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped Classical
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

theorem relativeProjectedRawD_onPath_corner21 {m : Ops K S.labels.Label}
    (st : Objectwise S.matrixIncidence S.labels.degree S.unitLabel m)
    {i j : Slot.{0}} {w : List (Sigma (relativeRawDegreeIndex21 S))}
    (p : S.matrixIncidence.Path i j (w.map (relativeRawLabelEquiv21 S).symm)) :
    relativeNormalBlockMk21 S K (rawCobDifferential21 (relativeRawOps21 S m)
      (bareCobOneBlock21 K w)) ∈ relativeProjectedCorner21 S K i j := by
  rw [relativeProjectedRawD_siteSums21]
  exact Submodule.sub_mem (relativeProjectedCorner21 S K i j)
    (relativeProjectedInsertionSum_corner21 S K st p) (relativeProjectedSplitSum_corner21 S K p)

theorem relativeProjectedRawD_oldBlock_endpoints21 {m : Ops K S.labels.Label}
    (st : Objectwise S.matrixIncidence S.labels.degree S.unitLabel m)
    (i j : Slot.{0}) (b : NonemptyBlock21 (relativeRawDegreeIndex21 S))
    (p : S.matrixIncidence.Path i j (relativeOldBlock21 S b)) :
    let z := relativeNormalBlockMk21 S K
      (rawCobDifferential21 (relativeRawOps21 S m) (bareBlock21 K b))
    relativeProjectedVertex21 S K i * z = z ∧ z * relativeProjectedVertex21 S K j = z := by
  have h := relativeProjectedRawD_onPath_corner21 S K st (w:=b.val) p
  rw [bareCobOneBlock21,dif_neg b.property] at h
  exact (relativeProjectedCorner_mem21 S K i j _).1 h

#print axioms relativeProjectedRawD_onPath_corner21
#print axioms relativeProjectedRawD_oldBlock_endpoints21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
