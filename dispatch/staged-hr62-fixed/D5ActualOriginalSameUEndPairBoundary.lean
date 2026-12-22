import D5ActualOriginalEndCechStacksTupleDifferential
import Mathlib.Algebra.BigOperators.Fin

/-! The restriction difference from actual local split sections
is the literal delta0 (with the original sign). This is the
native terminal algebraic recovery once those split sections
have actually been obtained from the same self-extension. -/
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

def nativeD5OriginalEndCechPairVertexRead
    (a : NativeD5OriginalEndCechOrderedSlots K T 0)
    (t : StacksIncreasingIndex 6 1) (j : Fin 2) :
    chartSections (nativeD5OriginalCechTupleOpen K t) (nativeActualMeetEndModuleSheaf T) :=
  (nativeActualMeetEndModuleSheaf T).val.map (nativeD5OriginalCechTupleDrop K t j).op
    (a ((Fin.succAboveOrderEmb j).trans t))

theorem nativeD5OriginalEndCechOrderedDifferential_zero_read_pair
    (a : NativeD5OriginalEndCechOrderedSlots K T 0) (t : StacksIncreasingIndex 6 1) :
    nativeD5OriginalEndCechOrderedDifferential K T 0 a t =
      nativeD5OriginalEndCechPairVertexRead K T a t 0 - nativeD5OriginalEndCechPairVertexRead K T a t 1 := by
  change (∑ j : Fin 2, (((-1 : ℤ) ^ (j : ℕ)) • nativeD5OriginalEndCechPairVertexRead K T a t j :
      chartSections (nativeD5OriginalCechTupleOpen K t) (nativeActualMeetEndModuleSheaf T))) = _
  rw [Fin.sum_univ_two]
  have h₀ : (-1 : ℤ) ^ ((0 : Fin 2) : ℕ) = 1 := by decide
  have h₁ : (-1 : ℤ) ^ ((1 : Fin 2) : ℕ) = -1 := by decide
  simp only [h₀, h₁, one_zsmul, neg_one_zsmul, sub_eq_add_neg]

theorem nativeD5OriginalEndCechDeltaZero_recovers_from_localSplitDifferences
    (c : NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T) ⊤ 1)
    (a : NativeD5OriginalEndCechOrderedSlots K T 0)
    (reads : ∀ t : StacksIncreasingIndex 6 1, nativeD5OriginalEndCechPairVertexRead K T a t 0 -
        nativeD5OriginalEndCechPairVertexRead K T a t 1 =
          nativeD5OriginalEndCechOrderedAddEquiv K T 1 c t) :
    ∃ b : NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T) ⊤ 0,
      nativeD5OriginalEndSheafTopDifferential K T 0 b = c := by
  let e := nativeD5OriginalEndCechOrderedAddEquiv K T 0
  let b := e.symm a
  refine ⟨b, (nativeD5OriginalEndCechOrderedAddEquiv K T 1).injective ?_⟩
  rw [nativeD5OriginalEndCechOrderedDifferential_compare K T 0 b]
  have hb : nativeD5OriginalEndCechOrderedAddEquiv K T 0 b = a := e.apply_symm_apply a
  rw [hb]
  funext t
  exact (nativeD5OriginalEndCechOrderedDifferential_zero_read_pair K T a t).trans (reads t)

#print axioms nativeD5OriginalEndCechOrderedDifferential_zero_read_pair
#print axioms nativeD5OriginalEndCechDeltaZero_recovers_from_localSplitDifferences
end HigherReconstruction.D5ActualAffine
end
