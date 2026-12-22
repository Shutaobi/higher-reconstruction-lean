import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeNormalPositiveWordSpan21

/-! A concrete coefficient map from the original ordered positive word
coordinates into the original ordinary relative quotient. The basis
retains the original blocks, flattened path and integral degree. It is
not yet a map from a presented enveloping category or a dg comparison. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular
open scoped Classical

variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

def relativeOrderedPositiveWordSupport21 (i j : Slot.{0}) (n : ℤ) :
    Submodule K (Words K (NonemptyBlock21 (relativeRawDegreeIndex21 S))) :=
  Finsupp.supported K K {w |
    let bs := FreeMonoid.toList w
    bs ≠ [] ∧ S.matrixIncidence.Path i j ((bs.map (relativeOldBlock21 S)).flatten) ∧
      rawCobBlockWeight21 bs = n}

def relativeOrderedPositiveWordValue21 (w : FreeMonoid (NonemptyBlock21 (relativeRawDegreeIndex21 S))) :
    RelativeNormalBlockAlgebra21 S K :=
  relativeNormalBlockMk21 S K (rawCobBlockWord21 K (FreeMonoid.toList w))

def relativeOrderedPositiveWordCoeff21 (i j : Slot.{0}) (n : ℤ) :
    relativeOrderedPositiveWordSupport21 S K i j n →ₗ[K] RelativeNormalBlockAlgebra21 S K :=
  (Finsupp.linearCombination K (relativeOrderedPositiveWordValue21 S K)).comp
    (relativeOrderedPositiveWordSupport21 S K i j n).subtype

def relativeOrderedPositiveWordAtom21 (i j : Slot.{0}) (n : ℤ)
    (bs : List (NonemptyBlock21 (relativeRawDegreeIndex21 S))) (hb : bs ≠ [])
    (hp : S.matrixIncidence.Path i j ((bs.map (relativeOldBlock21 S)).flatten))
    (hn : rawCobBlockWeight21 bs = n) : relativeOrderedPositiveWordSupport21 S K i j n :=
  ⟨Finsupp.single (FreeMonoid.ofList bs) 1,
    Finsupp.single_mem_supported K _ ⟨hb,hp,hn⟩⟩

theorem relativeOrderedPositiveWordCoeff_onWord21 (i j : Slot.{0}) (n : ℤ)
    (bs : List (NonemptyBlock21 (relativeRawDegreeIndex21 S))) (hb : bs ≠ [])
    (hp : S.matrixIncidence.Path i j ((bs.map (relativeOldBlock21 S)).flatten))
    (hn : rawCobBlockWeight21 bs = n) :
    relativeOrderedPositiveWordCoeff21 S K i j n
      (relativeOrderedPositiveWordAtom21 S K i j n bs hb hp hn) =
        relativeNormalBlockMk21 S K (rawCobBlockWord21 K bs) := by
  change Finsupp.linearCombination K (relativeOrderedPositiveWordValue21 S K)
      (Finsupp.single (FreeMonoid.ofList bs) 1) =
    relativeOrderedPositiveWordValue21 S K (FreeMonoid.ofList bs)
  rw [Finsupp.linearCombination_single, one_smul]

theorem relativeOrderedPositiveWordCoeff_raw21 (i j : Slot.{0}) (n : ℤ)
    (v : relativeOrderedPositiveWordSupport21 S K i j n) :
    relativeOrderedPositiveWordCoeff21 S K i j n v =
      relativeNormalBlockMk21 S K ((rawCobWordCoordinates21 K (relativeRawDegreeIndex21 S)).symm v.val) := by
  change Finsupp.linearCombination K (relativeOrderedPositiveWordValue21 S K) v.val = _
  have h := relativeNormalWordSum21 S K
    ((rawCobWordCoordinates21 K (relativeRawDegreeIndex21 S)).symm v.val)
  rw [AlgEquiv.apply_symm_apply] at h
  exact h.symm

theorem relativeOrderedPositiveWord_empty21 (i j : Slot.{0}) (n : ℤ)
    (v : relativeOrderedPositiveWordSupport21 S K i j n) : v.val 1 = 0 := by
  by_contra hn
  have h := (Finsupp.mem_supported K v.val).mp v.property (Finsupp.mem_support_iff.mpr hn)
  change (FreeMonoid.toList (1 : FreeMonoid (NonemptyBlock21 (relativeRawDegreeIndex21 S))) ≠ []) ∧ _ at h
  exact h.1 rfl

theorem relativeOrderedPositiveWordCoeff_memPositive21 (i j : Slot.{0}) (n : ℤ)
    (v : relativeOrderedPositiveWordSupport21 S K i j n) :
    relativeOrderedPositiveWordCoeff21 S K i j n v ∈ relativeNormalPositiveWordSpan21 S K := by
  rw [relativeOrderedPositiveWordCoeff_raw21]
  apply relativeNormalWordSum_memPositive21
  rw [AlgEquiv.apply_symm_apply]
  exact relativeOrderedPositiveWord_empty21 S K i j n v

theorem relativeOrderedPositiveWordCoeff_memIntegral21 (i j : Slot.{0}) (n : ℤ)
    (v : relativeOrderedPositiveWordSupport21 S K i j n) :
    relativeOrderedPositiveWordCoeff21 S K i j n v ∈ relativeNormalIntegralImage21 S K n := by
  change Finsupp.linearCombination K (relativeOrderedPositiveWordValue21 S K) v.val ∈ _
  apply BarTriangular.combination_mem
  intro w hw
  have h := (Finsupp.mem_supported K v.val).mp v.property hw
  change _ ∧ _ ∧ rawCobBlockWeight21 (FreeMonoid.toList w) = n at h
  have hh := relativeNormalIntegralImage_word21 S K (FreeMonoid.toList w)
  rwa [h.2.2] at hh

#print axioms relativeOrderedPositiveWordCoeff21
#print axioms relativeOrderedPositiveWordCoeff_onWord21
#print axioms relativeOrderedPositiveWordCoeff_raw21
#print axioms relativeOrderedPositiveWord_empty21
#print axioms relativeOrderedPositiveWordCoeff_memPositive21
#print axioms relativeOrderedPositiveWordCoeff_memIntegral21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
