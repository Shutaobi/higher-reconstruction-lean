import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOrderedReadBackRelations21

/-! The two literal kernel word shapes from COS Corollary 3.10, inside
the already existing ordered, fixed-degree original word coefficient
space. The span is defined by the displayed old words, not by a kernel
of μ or an isomorphism hypothesis. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

inductive RelativeCOSOrderedKernelWord21 (i j : Slot.{0}) (n : ℤ) :
    relativeOrderedPositiveWordSupport21 S K i j n → Prop where
  | insertion (t : Slot.{0})
      (pre post : List (NonemptyBlock21 (relativeRawDegreeIndex21 S)))
      (hne : pre ++ post ≠ [])
      (_left : S.matrixIncidence.Path i t ((pre.map (relativeOldBlock21 S)).flatten))
      (_right : S.matrixIncidence.Path t j ((post.map (relativeOldBlock21 S)).flatten))
      (pins : S.matrixIncidence.Path i j
        (((pre ++ (relativeCOSLocalUnitBlock21 S t :: post)).map (relativeOldBlock21 S)).flatten))
      (pdel : S.matrixIncidence.Path i j (((pre ++ post).map (relativeOldBlock21 S)).flatten))
      (dins : rawCobBlockWeight21 (pre ++ (relativeCOSLocalUnitBlock21 S t :: post)) = n)
      (ddel : rawCobBlockWeight21 (pre ++ post) = n) :
      RelativeCOSOrderedKernelWord21 i j n
        (relativeOrderedPositiveWordAtom21 S K i j n
          (pre ++ (relativeCOSLocalUnitBlock21 S t :: post))
          (fun h => List.cons_ne_nil _ _ (List.append_eq_nil_iff.mp h).2) pins dins -
        relativeOrderedPositiveWordAtom21 S K i j n (pre ++ post) hne pdel ddel)
  | high (a : Slot.{0}) (b : NonemptyBlock21 (relativeRawDegreeIndex21 S))
      (pre post : List (NonemptyBlock21 (relativeRawDegreeIndex21 S)))
      (_hu : relativeRawUnitLetter21 S a ∈ b.val) (_hl : 2 ≤ b.val.length)
      (p : S.matrixIncidence.Path i j (((pre ++ (b :: post)).map (relativeOldBlock21 S)).flatten))
      (d : rawCobBlockWeight21 (pre ++ (b :: post)) = n) :
      RelativeCOSOrderedKernelWord21 i j n
        (relativeOrderedPositiveWordAtom21 S K i j n (pre ++ (b :: post))
          (fun h => List.cons_ne_nil _ _ (List.append_eq_nil_iff.mp h).2) p d)

def relativeCOSOrderedKernelSpan21 (i j : Slot.{0}) (n : ℤ) :
    Submodule K (relativeOrderedPositiveWordSupport21 S K i j n) :=
  Submodule.span K {v | RelativeCOSOrderedKernelWord21 S K i j n v}

#print axioms RelativeCOSOrderedKernelWord21
#print axioms relativeCOSOrderedKernelSpan21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
