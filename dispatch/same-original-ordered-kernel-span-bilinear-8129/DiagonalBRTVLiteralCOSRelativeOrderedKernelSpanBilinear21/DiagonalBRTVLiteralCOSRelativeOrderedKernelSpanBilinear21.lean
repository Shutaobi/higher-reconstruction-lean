import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOrderedPositiveWordBasisSpan21
import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOrderedKernelAtomSpanContexts21

/-! The actual 8036 ordered word multiplication is compatible in both
variables with the explicit two-shape COS relation spans. Extend first
in the relation variable, then in the finite typed context. The final
difference belongs to the same degree n+m span, before any liftQ. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

theorem relativeCOSOrderedKernelSpan_mulRight21 (i j r : Slot.{0}) (n m : ℤ)
    {x : relativeOrderedPositiveWordSupport21 S K i j n}
    (hx : x ∈ relativeCOSOrderedKernelSpan21 S K i j n)
    (y : relativeOrderedPositiveWordSupport21 S K j r m) :
    relativeOrderedPositiveWordMul21 S K i j r n m x y ∈
      relativeCOSOrderedKernelSpan21 S K i r (n+m) := by
  let P := (relativeCOSOrderedKernelSpan21 S K i r (n+m)).comap
    (relativeCOSOrderedWordLeftMulLinear21 S K i j r n m x)
  have hy : y ∈ P := relativeCOSOrderedPositiveWord_mem_of_atoms21 S K j r m P
    (fun bs hb hp hd => relativeCOSOrderedKernelSpan_mulRightAtom21 S K i j r n m hx bs hb hp hd) y
  exact hy

theorem relativeCOSOrderedKernelSpan_mulLeft21 (i j r : Slot.{0}) (n m : ℤ)
    (x : relativeOrderedPositiveWordSupport21 S K i j n)
    {y : relativeOrderedPositiveWordSupport21 S K j r m}
    (hy : y ∈ relativeCOSOrderedKernelSpan21 S K j r m) :
    relativeOrderedPositiveWordMul21 S K i j r n m x y ∈
      relativeCOSOrderedKernelSpan21 S K i r (n+m) := by
  let P := (relativeCOSOrderedKernelSpan21 S K i r (n+m)).comap
    (relativeCOSOrderedWordRightMulLinear21 S K i j r n m y)
  have hx : x ∈ P := relativeCOSOrderedPositiveWord_mem_of_atoms21 S K i j n P
    (fun bs hb hp hd => relativeCOSOrderedKernelSpan_mulLeftAtom21 S K i j r n m hy bs hb hp hd) x
  exact hx

theorem relativeCOSOrderedWordMul_congrSpan21 (i j r : Slot.{0}) (n m : ℤ)
    {x x' : relativeOrderedPositiveWordSupport21 S K i j n}
    {y y' : relativeOrderedPositiveWordSupport21 S K j r m}
    (hx : x - x' ∈ relativeCOSOrderedKernelSpan21 S K i j n)
    (hy : y - y' ∈ relativeCOSOrderedKernelSpan21 S K j r m) :
    relativeOrderedPositiveWordMul21 S K i j r n m x y -
      relativeOrderedPositiveWordMul21 S K i j r n m x' y' ∈
        relativeCOSOrderedKernelSpan21 S K i r (n+m) := by
  let P := relativeCOSOrderedKernelSpan21 S K i r (n+m)
  let R := relativeCOSOrderedWordRightMulLinear21 S K i j r n m y
  let L := relativeCOSOrderedWordLeftMulLinear21 S K i j r n m x'
  have hr : R (x - x') ∈ P := relativeCOSOrderedKernelSpan_mulRight21 S K i j r n m hx y
  have hl : L (y - y') ∈ P := relativeCOSOrderedKernelSpan_mulLeft21 S K i j r n m x' hy
  rw [map_sub] at hr hl
  have h := P.add_mem hr hl
  change (relativeOrderedPositiveWordMul21 S K i j r n m x y -
      relativeOrderedPositiveWordMul21 S K i j r n m x' y) +
    (relativeOrderedPositiveWordMul21 S K i j r n m x' y -
      relativeOrderedPositiveWordMul21 S K i j r n m x' y') ∈ P at h
  rwa [sub_add_sub_cancel] at h

#print axioms relativeCOSOrderedKernelSpan_mulRight21
#print axioms relativeCOSOrderedKernelSpan_mulLeft21
#print axioms relativeCOSOrderedWordMul_congrSpan21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
