import D5ActualOriginalEndCechStacksTupleDifferential
import Mathlib.Algebra.BigOperators.Fin

/-! The degree-one differential on a literal original triple
is the three signed restrictions of the SAME actual End(T).
This is the elementary cocycle equation, not Ext vanishing. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
open scoped BigOperators
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)

abbrev NativeD5OriginalEndCechTripleSlot (t : StacksIncreasingIndex 6 2) :=
  chartSections (nativeD5OriginalCechTupleOpen K t) (nativeActualMeetEndModuleSheaf T)

def nativeD5OriginalEndCechTripleRead
    (g : NativeD5OriginalEndCechOrderedSlots K T 1)
    (t : StacksIncreasingIndex 6 2) (j : Fin 3) : NativeD5OriginalEndCechTripleSlot K T t :=
  (nativeActualMeetEndModuleSheaf T).val.map (nativeD5OriginalCechTupleDrop K t j).op
    (g ((Fin.succAboveOrderEmb j).trans t))

theorem nativeD5OriginalEndCechTriple_signedZero
    (g : NativeD5OriginalEndCechOrderedSlots K T 1) (t : StacksIncreasingIndex 6 2)
    (hz : nativeD5OriginalEndCechOrderedDifferential K T 1 g t = 0) :
    nativeD5OriginalEndCechTripleRead K T g t 0 -
      nativeD5OriginalEndCechTripleRead K T g t 1 +
        nativeD5OriginalEndCechTripleRead K T g t 2 = 0 := by
  change (∑ j : Fin 3, (((-1 : ℤ) ^ (j : ℕ)) • nativeD5OriginalEndCechTripleRead K T g t j :
    NativeD5OriginalEndCechTripleSlot K T t)) = 0 at hz
  rw [Fin.sum_univ_three] at hz
  have h₀ : (-1 : ℤ) ^ ((0 : Fin 3) : ℕ) = 1 := by decide
  have h₁ : (-1 : ℤ) ^ ((1 : Fin 3) : ℕ) = -1 := by decide
  have h₂ : (-1 : ℤ) ^ ((2 : Fin 3) : ℕ) = 1 := by decide
  simpa only [h₀, h₁, h₂, one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz

#print axioms nativeD5OriginalEndCechTripleRead
#print axioms nativeD5OriginalEndCechTriple_signedZero
end HigherReconstruction.D5ActualAffine
end
