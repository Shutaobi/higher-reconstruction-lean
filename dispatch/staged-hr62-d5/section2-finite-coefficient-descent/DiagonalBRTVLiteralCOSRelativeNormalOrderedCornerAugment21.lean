import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeNormalOrderedCornerProject21
import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeNormalScalarAugmentation21

/-! Every actual ordered corner projects into the augmentation ideal of
the original ordinary relative RingQuot, independently of the word-span
proof of exhaustivity. No category or differential is constructed. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows

variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

theorem relativeNormalScalarAug_orderedProject21 (i j : Slot.{0}) (z : RelativeNormalBlockAlgebra21 S K) :
    relativeNormalScalarAug21 S K (relativeNormalOrderedCornerProject21 S K i j z) = 0 := by
  change relativeNormalScalarAug21 S K
    (relativeNormalBlockMk21 S K (bareCobOneBlock21 K [relativeRawUnitLetter21 S i]) * z *
      relativeNormalBlockMk21 S K (bareCobOneBlock21 K [relativeRawUnitLetter21 S j])) = 0
  simp only [map_mul, relativeNormalScalarAug_J21, mul_zero]

theorem relativeNormalOrderedCornerRange_le_augKer21 (p : Slot.{0} × Slot.{0}) :
    relativeNormalOrderedCornerRange21 S K p ≤ LinearMap.ker (relativeNormalScalarAug21 S K).toLinearMap := by
  intro z hz
  obtain ⟨x,rfl⟩ := LinearMap.mem_range.mp hz
  exact LinearMap.mem_ker.mpr (relativeNormalScalarAug_orderedProject21 S K p.1 p.2 x)

theorem relativeNormalOrderedCornerRanges_le_augKer21 :
    (⨆ p : Slot.{0} × Slot.{0}, relativeNormalOrderedCornerRange21 S K p) ≤
      LinearMap.ker (relativeNormalScalarAug21 S K).toLinearMap :=
  iSup_le (relativeNormalOrderedCornerRange_le_augKer21 S K)

#print axioms relativeNormalScalarAug_orderedProject21
#print axioms relativeNormalOrderedCornerRange_le_augKer21
#print axioms relativeNormalOrderedCornerRanges_le_augKer21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
