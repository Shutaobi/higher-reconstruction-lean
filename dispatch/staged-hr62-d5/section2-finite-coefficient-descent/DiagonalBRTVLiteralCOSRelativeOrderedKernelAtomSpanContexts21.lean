import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOrderedKernelAtomContexts21
import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOrderedWordMulLinear21

/-! In the same native degree and endpoints, a single ordered atom
acts on the entire displayed normalization relation span. The line
through the comap is the actual 8036 multiplication, not a kernel
replacement and not a completed word calculation. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

theorem relativeCOSOrderedKernelSpan_mulRightAtom21
    (i j r : Slot.{0}) (n m : ℤ) {x : relativeOrderedPositiveWordSupport21 S K i j n}
    (hx : x ∈ relativeCOSOrderedKernelSpan21 S K i j n)
    (bs : List (NonemptyBlock21 (relativeRawDegreeIndex21 S))) (hb : bs ≠ [])
    (hp : S.matrixIncidence.Path j r ((bs.map (relativeOldBlock21 S)).flatten))
    (hd : rawCobBlockWeight21 bs = m) :
    relativeOrderedPositiveWordMul21 S K i j r n m x
      (relativeOrderedPositiveWordAtom21 S K j r m bs hb hp hd) ∈
      relativeCOSOrderedKernelSpan21 S K i r (n+m) := by
  let a := relativeOrderedPositiveWordAtom21 S K j r m bs hb hp hd
  let R := relativeCOSOrderedWordRightMulLinear21 S K i j r n m a
  have h : relativeCOSOrderedKernelSpan21 S K i j n ≤
      (relativeCOSOrderedKernelSpan21 S K i r (n+m)).comap R := by
    apply Submodule.span_le.mpr
    intro z hz
    change RelativeCOSOrderedKernelWord21 S K i j n z at hz
    change relativeOrderedPositiveWordMul21 S K i j r n m z a ∈
      relativeCOSOrderedKernelSpan21 S K i r (n+m)
    exact Submodule.subset_span
      (relativeCOSOrderedKernelWord_mulRightAtom21 S K i j r n m hz bs hb hp hd)
  exact h hx

theorem relativeCOSOrderedKernelSpan_mulLeftAtom21
    (i j r : Slot.{0}) (n m : ℤ) {y : relativeOrderedPositiveWordSupport21 S K j r m}
    (hy : y ∈ relativeCOSOrderedKernelSpan21 S K j r m)
    (bs : List (NonemptyBlock21 (relativeRawDegreeIndex21 S))) (hb : bs ≠ [])
    (hp : S.matrixIncidence.Path i j ((bs.map (relativeOldBlock21 S)).flatten))
    (hd : rawCobBlockWeight21 bs = n) :
    relativeOrderedPositiveWordMul21 S K i j r n m
      (relativeOrderedPositiveWordAtom21 S K i j n bs hb hp hd) y ∈
      relativeCOSOrderedKernelSpan21 S K i r (n+m) := by
  let a := relativeOrderedPositiveWordAtom21 S K i j n bs hb hp hd
  let L := relativeCOSOrderedWordLeftMulLinear21 S K i j r n m a
  have h : relativeCOSOrderedKernelSpan21 S K j r m ≤
      (relativeCOSOrderedKernelSpan21 S K i r (n+m)).comap L := by
    apply Submodule.span_le.mpr
    intro z hz
    change RelativeCOSOrderedKernelWord21 S K j r m z at hz
    change relativeOrderedPositiveWordMul21 S K i j r n m a z ∈
      relativeCOSOrderedKernelSpan21 S K i r (n+m)
    exact Submodule.subset_span
      (relativeCOSOrderedKernelWord_mulLeftAtom21 S K i j r n m hz bs hb hp hd)
  exact h hy

#print axioms relativeCOSOrderedKernelSpan_mulRightAtom21
#print axioms relativeCOSOrderedKernelSpan_mulLeftAtom21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
