import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOrderedPositiveWordCoefficient21

/-! Finite actual basis expansion of the existing ordered supported
word coefficient module. The submodule tested below is in that typed
source, not in an enlarged Finsupp space and not in the relative ring. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular
open scoped Classical BigOperators
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

theorem relativeCOSOrderedPositiveWord_mem_of_atoms21 (i j : Slot.{0}) (n : ℤ)
    (P : Submodule K (relativeOrderedPositiveWordSupport21 S K i j n))
    (hP : ∀ (bs : List (NonemptyBlock21 (relativeRawDegreeIndex21 S))) (hb : bs ≠ [])
      (hp : S.matrixIncidence.Path i j ((bs.map (relativeOldBlock21 S)).flatten))
      (hd : rawCobBlockWeight21 bs = n),
      relativeOrderedPositiveWordAtom21 S K i j n bs hb hp hd ∈ P)
    (v : relativeOrderedPositiveWordSupport21 S K i j n) : v ∈ P := by
  let U := relativeOrderedPositiveWordSupport21 S K i j n
  let valid (w : FreeMonoid (NonemptyBlock21 (relativeRawDegreeIndex21 S))) : Prop :=
    FreeMonoid.toList w ≠ [] ∧
      S.matrixIncidence.Path i j (((FreeMonoid.toList w).map (relativeOldBlock21 S)).flatten) ∧
      rawCobBlockWeight21 (FreeMonoid.toList w) = n
  let a (w : FreeMonoid (NonemptyBlock21 (relativeRawDegreeIndex21 S))) : U :=
    if h : valid w then relativeOrderedPositiveWordAtom21 S K i j n
      (FreeMonoid.toList w) h.1 h.2.1 h.2.2 else 0
  have hv {w : FreeMonoid (NonemptyBlock21 (relativeRawDegreeIndex21 S))}
      (hw : w ∈ v.val.support) : valid w :=
    (Finsupp.mem_supported K v.val).mp v.property hw
  have ha {w : FreeMonoid (NonemptyBlock21 (relativeRawDegreeIndex21 S))}
      (hw : w ∈ v.val.support) :
      a w = relativeOrderedPositiveWordAtom21 S K i j n
        (FreeMonoid.toList w) (hv hw).1 (hv hw).2.1 (hv hw).2.2 :=
    dif_pos (hv hw)
  have he : Finsupp.linearCombination K a v.val = v := by
    apply Subtype.ext
    change U.subtype (Finsupp.linearCombination K a v.val) = v.val
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    calc
      _ = v.val.sum Finsupp.single := by
        unfold Finsupp.sum
        apply Finset.sum_congr rfl
        intro w hw
        rw [map_smul, ha hw]
        change v.val w • Finsupp.single w (1 : K) = Finsupp.single w (v.val w)
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      _ = v.val := Finsupp.sum_single v.val
  rw [← he]
  apply BarTriangular.combination_mem
  intro w hw
  rw [ha hw]
  exact hP (FreeMonoid.toList w) (hv hw).1 (hv hw).2.1 (hv hw).2.2

#print axioms relativeCOSOrderedPositiveWord_mem_of_atoms21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
