import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOrderedPositiveWordCoefficient21
import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeProjectedCorner21
import HigherReconstruction.LQProof

/-! Read back the actual ordered finite block coefficients into the same
graded absorbing corner of the original μ. This is the word-level leg
from the non-unital ordered tensor coordinates, before imposing the
published unit-kernel relations; no new normalized algebra is defined. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

theorem relativeCOSPositiveWord_inCorner21
    (bs : List (NonemptyBlock21 (relativeRawDegreeIndex21 S))) (hne : bs ≠ [])
    {i j : Slot.{0}}
    (hp : S.matrixIncidence.Path i j ((bs.map (relativeOldBlock21 S)).flatten)) :
    relativeNormalBlockMk21 S K (rawCobBlockWord21 K bs) ∈
      relativeProjectedCorner21 S K i j := by
  induction bs generalizing i j with
  | nil => exact (hne rfl).elim
  | cons b bs ih =>
      have p : S.matrixIncidence.Path i j
          (relativeOldBlock21 S b ++ (bs.map (relativeOldBlock21 S)).flatten) := by
        simpa only [List.map_cons, List.flatten_cons] using hp
      obtain ⟨s,hb,ht⟩ := FiniteTw.Composable.cut (G:=S.matrixIncidence) p
      have hB : relativeNormalBlockMk21 S K (bareBlock21 K b) ∈
          relativeProjectedCorner21 S K i s := by
        have h := relativeProjectedJ_corner21 S K (w:=b.val) hb
        rw [relativeProjectedJ_nonempty21 S K b.property] at h
        exact h
      by_cases hn : bs = []
      · subst bs
        change S.matrixIncidence.Path s j [] at ht
        cases ht
        simpa only [rawCobBlockWord21, List.map_cons, List.map_nil, List.prod_cons,
          List.prod_nil, mul_one] using hB
      · have hT : relativeNormalBlockMk21 S K (rawCobBlockWord21 K bs) ∈
            relativeProjectedCorner21 S K s j := ih hn ht
        have hl := ((relativeProjectedCorner_mem21 S K i s _).1 hB).1
        have hr := ((relativeProjectedCorner_mem21 S K s j _).1 hT).2
        have hcons : relativeNormalBlockMk21 S K (rawCobBlockWord21 K (b :: bs)) =
            relativeNormalBlockMk21 S K (bareBlock21 K b) *
              relativeNormalBlockMk21 S K (rawCobBlockWord21 K bs) := by
          simp only [rawCobBlockWord21, List.map_cons, List.prod_cons, map_mul]
        rw [hcons]
        exact (relativeProjectedCorner_mem21 S K i j _).2
          ⟨by rw [← mul_assoc, hl], by rw [mul_assoc, hr]⟩

theorem relativeCOSPositiveCoeff_inCorner21 (i j : Slot.{0}) (n : ℤ)
    (v : relativeOrderedPositiveWordSupport21 S K i j n) :
    relativeOrderedPositiveWordCoeff21 S K i j n v ∈ relativeProjectedCorner21 S K i j := by
  change Finsupp.linearCombination K (relativeOrderedPositiveWordValue21 S K) v.val ∈ _
  apply BarTriangular.combination_mem
  intro w hw
  have h := (Finsupp.mem_supported K v.val).mp v.property hw
  change FreeMonoid.toList w ≠ [] ∧
    S.matrixIncidence.Path i j (((FreeMonoid.toList w).map (relativeOldBlock21 S)).flatten) ∧
    rawCobBlockWeight21 (FreeMonoid.toList w) = n at h
  exact relativeCOSPositiveWord_inCorner21 S K (FreeMonoid.toList w) h.1 h.2.1

def relativeCOSOrderedPositiveReadBack21 (i j : Slot.{0}) (n : ℤ) :
    relativeOrderedPositiveWordSupport21 S K i j n →ₗ[K]
      ↥(relativeProjectedCorner21 S K i j ⊓ relativeNormalIntegralImage21 S K n) :=
  (relativeOrderedPositiveWordCoeff21 S K i j n).codRestrict _
    (fun v => ⟨relativeCOSPositiveCoeff_inCorner21 S K i j n v,
      relativeOrderedPositiveWordCoeff_memIntegral21 S K i j n v⟩)

theorem relativeCOSOrderedPositiveReadBack_atom21 (i j : Slot.{0}) (n : ℤ)
    (bs : List (NonemptyBlock21 (relativeRawDegreeIndex21 S))) (hne : bs ≠ [])
    (hp : S.matrixIncidence.Path i j ((bs.map (relativeOldBlock21 S)).flatten))
    (hn : rawCobBlockWeight21 bs = n) :
    (relativeCOSOrderedPositiveReadBack21 S K i j n
        (relativeOrderedPositiveWordAtom21 S K i j n bs hne hp hn)).val =
      relativeNormalBlockMk21 S K (rawCobBlockWord21 K bs) :=
  relativeOrderedPositiveWordCoeff_onWord21 S K i j n bs hne hp hn

#print axioms relativeCOSPositiveWord_inCorner21
#print axioms relativeCOSPositiveCoeff_inCorner21
#print axioms relativeCOSOrderedPositiveReadBack21
#print axioms relativeCOSOrderedPositiveReadBack_atom21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
