import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOrderedQuotientReadBack21

/-! The fixed (i,j,n) reverse detector before the original μ quotient.
It uses the original free algebra word equivalence, filters at exactly
the pre-existing ordered positive support, then takes its actual native
mkQ. No annihilation of the μ congruence is presumed. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular
open scoped Classical
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

abbrev relativeCOSOrderedDetectorAccepts21 (i j : Slot.{0}) (n : ℤ)
    (w : FreeMonoid (NonemptyBlock21 (relativeRawDegreeIndex21 S))) : Prop :=
  let bs := FreeMonoid.toList w
  bs ≠ [] ∧ S.matrixIncidence.Path i j ((bs.map (relativeOldBlock21 S)).flatten) ∧
    rawCobBlockWeight21 bs = n

def relativeCOSOrderedWordFilter21 (i j : Slot.{0}) (n : ℤ) :
    Words K (NonemptyBlock21 (relativeRawDegreeIndex21 S)) →ₗ[K]
      relativeOrderedPositiveWordSupport21 S K i j n where
  toFun v := ⟨v.filter (relativeCOSOrderedDetectorAccepts21 S i j n), by
    apply (Finsupp.mem_supported K _).mpr
    intro w hw
    by_contra h
    have hp : ¬relativeCOSOrderedDetectorAccepts21 S i j n w := h
    exact (Finsupp.mem_support_iff.mp hw) (by rw [Finsupp.filter_apply, if_neg hp])⟩
  map_add' v u := by
    apply Subtype.ext
    exact Finsupp.filter_add
  map_smul' a v := by
    apply Subtype.ext
    apply Finsupp.ext
    intro w
    let p := relativeCOSOrderedDetectorAccepts21 S i j n
    change (Finsupp.filter p (a • v)) w =
      (a • Finsupp.filter p v : Words K (NonemptyBlock21 (relativeRawDegreeIndex21 S))) w
    simp only [Finsupp.filter_apply, Finsupp.smul_apply]
    split <;> simp

theorem relativeCOSOrderedWordFilter_fixed21 (i j : Slot.{0}) (n : ℤ)
    (v : relativeOrderedPositiveWordSupport21 S K i j n) :
    relativeCOSOrderedWordFilter21 S K i j n v.val = v := by
  apply Subtype.ext
  apply Finsupp.ext
  intro w
  change (Finsupp.filter (relativeCOSOrderedDetectorAccepts21 S i j n) v.val) w = v.val w
  rw [Finsupp.filter_apply]
  by_cases hw : relativeCOSOrderedDetectorAccepts21 S i j n w
  · rw [if_pos hw]
  · have hz : v.val w = 0 := by
      by_contra hn
      exact hw ((Finsupp.mem_supported K v.val).mp v.property (Finsupp.mem_support_iff.mpr hn))
    rw [if_neg hw, hz]

def relativeCOSOrderedRawDetector21 (i j : Slot.{0}) (n : ℤ) :
    RawBlockAlgebra21 K (relativeRawDegreeIndex21 S) →ₗ[K]
      RelativeCOSOrderedWordQuotient21 S K i j n :=
  ((relativeCOSOrderedKernelSpan21 S K i j n).mkQ.comp
    (relativeCOSOrderedWordFilter21 S K i j n)).comp
      (rawCobWordCoordinates21 K (relativeRawDegreeIndex21 S)).toLinearMap

theorem relativeCOSOrderedRawDetector_supported21 (i j : Slot.{0}) (n : ℤ)
    (v : relativeOrderedPositiveWordSupport21 S K i j n) :
    relativeCOSOrderedRawDetector21 S K i j n
      ((rawCobWordCoordinates21 K (relativeRawDegreeIndex21 S)).symm v.val) =
        (relativeCOSOrderedKernelSpan21 S K i j n).mkQ v := by
  let E := rawCobWordCoordinates21 K (relativeRawDegreeIndex21 S)
  let P := relativeCOSOrderedKernelSpan21 S K i j n
  change P.mkQ (relativeCOSOrderedWordFilter21 S K i j n (E (E.symm v.val))) = P.mkQ v
  rw [AlgEquiv.apply_symm_apply, relativeCOSOrderedWordFilter_fixed21]

theorem relativeCOSOrderedRawDetector_atom21 (i j : Slot.{0}) (n : ℤ)
    (bs : List (NonemptyBlock21 (relativeRawDegreeIndex21 S))) (hb : bs ≠ [])
    (hp : S.matrixIncidence.Path i j ((bs.map (relativeOldBlock21 S)).flatten))
    (hn : rawCobBlockWeight21 bs = n) :
    relativeCOSOrderedRawDetector21 S K i j n (rawCobBlockWord21 K bs) =
      (relativeCOSOrderedKernelSpan21 S K i j n).mkQ
        (relativeOrderedPositiveWordAtom21 S K i j n bs hb hp hn) := by
  let a := relativeOrderedPositiveWordAtom21 S K i j n bs hb hp hn
  let P := relativeCOSOrderedKernelSpan21 S K i j n
  change P.mkQ (relativeCOSOrderedWordFilter21 S K i j n
    (rawCobWordCoordinates21 K (relativeRawDegreeIndex21 S) (rawCobBlockWord21 K bs))) = P.mkQ a
  rw [rawCobWordCoordinates_word21]
  exact congrArg P.mkQ (relativeCOSOrderedWordFilter_fixed21 S K i j n a)

#print axioms relativeCOSOrderedWordFilter21
#print axioms relativeCOSOrderedWordFilter_fixed21
#print axioms relativeCOSOrderedRawDetector21
#print axioms relativeCOSOrderedRawDetector_supported21
#print axioms relativeCOSOrderedRawDetector_atom21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
