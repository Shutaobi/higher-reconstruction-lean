import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOrderedPositiveWordBilinear21

/-! Linear action of either factor of the exact original ordered word
product already constructed in 8036. The actual old support, outer
indices and combined degree n+m are retained. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

def relativeCOSOrderedWordRightMulLinear21 (i j r : Slot.{0}) (n m : ℤ)
    (y : relativeOrderedPositiveWordSupport21 S K j r m) :
    relativeOrderedPositiveWordSupport21 S K i j n →ₗ[K]
      relativeOrderedPositiveWordSupport21 S K i r (n+m) where
  toFun x := relativeOrderedPositiveWordMul21 S K i j r n m x y
  map_add' x z := by
    apply Subtype.ext
    change (x.val + z.val) * y.val = x.val * y.val + z.val * y.val
    exact add_mul _ _ _
  map_smul' a x := by
    apply Subtype.ext
    change (a • x.val) * y.val = a • (x.val * y.val)
    rw [smul_mul_assoc]

def relativeCOSOrderedWordLeftMulLinear21 (i j r : Slot.{0}) (n m : ℤ)
    (x : relativeOrderedPositiveWordSupport21 S K i j n) :
    relativeOrderedPositiveWordSupport21 S K j r m →ₗ[K]
      relativeOrderedPositiveWordSupport21 S K i r (n+m) where
  toFun y := relativeOrderedPositiveWordMul21 S K i j r n m x y
  map_add' y z := by
    apply Subtype.ext
    change x.val * (y.val + z.val) = x.val * y.val + x.val * z.val
    exact mul_add _ _ _
  map_smul' a y := by
    apply Subtype.ext
    change x.val * (a • y.val) = a • (x.val * y.val)
    rw [mul_smul_comm]

#print axioms relativeCOSOrderedWordRightMulLinear21
#print axioms relativeCOSOrderedWordLeftMulLinear21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
