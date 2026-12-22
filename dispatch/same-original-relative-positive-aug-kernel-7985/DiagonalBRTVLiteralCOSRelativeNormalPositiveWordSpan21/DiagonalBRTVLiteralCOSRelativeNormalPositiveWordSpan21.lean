import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeNormalIntegralExhausts21

/-! Finite support in the original relative RingQuot. Removing the empty
raw monoid coordinate leaves only projected nonempty words. This argument
does not use an augmentation, a normal form on the quotient, or a d. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular
open scoped Classical

variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

def relativeNormalPositiveWordSpan21 : Submodule K (RelativeNormalBlockAlgebra21 S K) :=
  Submodule.span K {x | ∃ bs : List (NonemptyBlock21 (relativeRawDegreeIndex21 S)),
    bs ≠ [] ∧ relativeNormalBlockMk21 S K (rawCobBlockWord21 K bs) = x}

theorem relativeNormalPositiveWord_mem21 {bs : List (NonemptyBlock21 (relativeRawDegreeIndex21 S))}
    (hb : bs ≠ []) :
    relativeNormalBlockMk21 S K (rawCobBlockWord21 K bs) ∈ relativeNormalPositiveWordSpan21 S K :=
  Submodule.subset_span ⟨bs,hb,rfl⟩

theorem relativeNormalWordSum_memPositive21 (x : RawBlockAlgebra21 K (relativeRawDegreeIndex21 S))
    (h0 : rawCobWordCoordinates21 K (relativeRawDegreeIndex21 S) x 1 = 0) :
    relativeNormalBlockMk21 S K x ∈ relativeNormalPositiveWordSpan21 S K := by
  rw [relativeNormalWordSum21 S K x]
  apply BarTriangular.combination_mem
  intro w hw
  refine relativeNormalPositiveWord_mem21 S K ?_
  intro he
  have u : w = 1 := congrArg FreeMonoid.ofList he
  subst w
  exact (Finsupp.mem_support_iff.mp hw) h0

#print axioms relativeNormalPositiveWordSpan21
#print axioms relativeNormalPositiveWord_mem21
#print axioms relativeNormalWordSum_memPositive21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
