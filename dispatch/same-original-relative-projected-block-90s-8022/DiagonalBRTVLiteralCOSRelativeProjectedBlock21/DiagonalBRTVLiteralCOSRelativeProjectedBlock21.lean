import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeNormalBlockRing21

/-! Read the actual raw block in the ordinary relative normalization:
a composable block keeps its original two endpoint idempotents, and a
block having no original path dies. There is no differential here. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped Classical
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

def relativeProjectedJ21 (w : List (Sigma (relativeRawDegreeIndex21 S))) :
    RelativeNormalBlockAlgebra21 S K :=
  relativeNormalBlockMk21 S K (bareCobOneBlock21 K w)

def relativeProjectedVertex21 (i : Slot.{0}) : RelativeNormalBlockAlgebra21 S K :=
  relativeProjectedJ21 S K [relativeRawUnitLetter21 S i]

theorem relativeProjectedJ_nil21 : relativeProjectedJ21 S K [] = 0 := by
  rw [relativeProjectedJ21, bareCobOneBlock21, dif_pos rfl, map_zero]

theorem relativeProjectedJ_nonempty21 {w : List (Sigma (relativeRawDegreeIndex21 S))}
    (h : w ≠ []) :
    relativeProjectedJ21 S K w = relativeNormalBlockMk21 S K (bareBlock21 K ⟨w,h⟩) := by
  rw [relativeProjectedJ21, bareCobOneBlock21, dif_neg h]

theorem relativeProjectedVertex_orthogonal21 (i j : Slot.{0}) (hne : i ≠ j) :
    relativeProjectedVertex21 S K i * relativeProjectedVertex21 S K j = 0 := by
  unfold relativeProjectedVertex21 relativeProjectedJ21
  rw [← map_mul]
  exact (relativeNormalBlockMk_rel21 S K (.orthogonal i j hne)).trans (map_zero _)

theorem relativeProjectedJ_off21 {w : List (Sigma (relativeRawDegreeIndex21 S))}
    (h : ¬ ∃ i j, S.matrixIncidence.Path i j (w.map (relativeRawLabelEquiv21 S).symm)) :
    relativeProjectedJ21 S K w = 0 := by
  by_cases hw : w = []
  · rw [hw, relativeProjectedJ_nil21]
  · rw [relativeProjectedJ_nonempty21 S K hw]
    exact (relativeNormalBlockMk_rel21 S K (.off ⟨w,hw⟩ h)).trans (map_zero _)

theorem relativeProjectedJ_left21 {w : List (Sigma (relativeRawDegreeIndex21 S))}
    {i j : Slot.{0}}
    (h : S.matrixIncidence.Path i j (w.map (relativeRawLabelEquiv21 S).symm)) :
    relativeProjectedVertex21 S K i * relativeProjectedJ21 S K w =
      relativeProjectedJ21 S K w := by
  by_cases hw : w = []
  · rw [hw, relativeProjectedJ_nil21, mul_zero]
  · change relativeNormalBlockMk21 S K (bareCobOneBlock21 K [relativeRawUnitLetter21 S i]) *
      relativeProjectedJ21 S K w = relativeProjectedJ21 S K w
    rw [relativeProjectedJ_nonempty21 S K hw, ← map_mul]
    exact relativeNormalBlockMk_rel21 S K (.left i j ⟨w,hw⟩ h)

theorem relativeProjectedJ_right21 {w : List (Sigma (relativeRawDegreeIndex21 S))}
    {i j : Slot.{0}}
    (h : S.matrixIncidence.Path i j (w.map (relativeRawLabelEquiv21 S).symm)) :
    relativeProjectedJ21 S K w * relativeProjectedVertex21 S K j =
      relativeProjectedJ21 S K w := by
  by_cases hw : w = []
  · rw [hw, relativeProjectedJ_nil21, zero_mul]
  · change relativeProjectedJ21 S K w *
      relativeNormalBlockMk21 S K (bareCobOneBlock21 K [relativeRawUnitLetter21 S j]) =
        relativeProjectedJ21 S K w
    rw [relativeProjectedJ_nonempty21 S K hw, ← map_mul]
    exact relativeNormalBlockMk_rel21 S K (.right i j ⟨w,hw⟩ h)

#print axioms relativeProjectedJ_nil21
#print axioms relativeProjectedJ_nonempty21
#print axioms relativeProjectedVertex_orthogonal21
#print axioms relativeProjectedJ_off21
#print axioms relativeProjectedJ_left21
#print axioms relativeProjectedJ_right21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
