import D5ActualOriginalSameUEndTripleSignedSum
import Mathlib.Tactic.Abel

/-! Assemble the additive cocycle law in the genuine End of the
same meet-coefficient sheaf on the original triple, starting
with the literal native delta1. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)

def nativeD5OriginalEndCechTripleEnd
    (g : NativeD5OriginalEndCechOrderedSlots K T 1)
    (t : StacksIncreasingIndex 6 2) (j : Fin 3) :
    End (nativeActualMeetCoefficientSheaf (nativeD5OriginalCechTupleOpen K t) T) :=
  nativeD5OriginalEndCechTripleRead K T g t j

theorem nativeD5OriginalEndCechTriple_cocycle
    (g : NativeD5OriginalEndCechOrderedSlots K T 1) (t : StacksIncreasingIndex 6 2)
    (hz : nativeD5OriginalEndCechOrderedDifferential K T 1 g t = 0) :
    nativeD5OriginalEndCechTripleEnd K T g t 2 + nativeD5OriginalEndCechTripleEnd K T g t 0 =
      nativeD5OriginalEndCechTripleEnd K T g t 1 := by
  let g₁₂ := nativeD5OriginalEndCechTripleEnd K T g t 0
  let g₀₂ := nativeD5OriginalEndCechTripleEnd K T g t 1
  let g₀₁ := nativeD5OriginalEndCechTripleEnd K T g t 2
  change g₀₁ + g₁₂ = g₀₂
  have h : g₁₂ - g₀₂ + g₀₁ = 0 := nativeD5OriginalEndCechTriple_signedZero K T g t hz
  calc
    g₀₁ + g₁₂ = (g₁₂ - g₀₂ + g₀₁) + g₀₂ := by abel
    _ = g₀₂ := by rw [h, zero_add]

theorem nativeD5OriginalEndCechTriple_cocycle_fromDeltaOne
    (c : NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T) ⊤ 1)
    (h : nativeD5OriginalEndSheafTopDifferential K T 1 c = 0) (t : StacksIncreasingIndex 6 2) :
    let g := nativeD5OriginalEndCechOrderedAddEquiv K T 1 c
    nativeD5OriginalEndCechTripleEnd K T g t 2 + nativeD5OriginalEndCechTripleEnd K T g t 0 =
      nativeD5OriginalEndCechTripleEnd K T g t 1 := by
  have hh : nativeD5OriginalEndCechOrderedDifferential K T 1
      (nativeD5OriginalEndCechOrderedAddEquiv K T 1 c) = 0 := by
    rw [← nativeD5OriginalEndCechOrderedDifferential_compare K T 1 c, h, map_zero]
  exact nativeD5OriginalEndCechTriple_cocycle K T _ t (congrFun hh t)

#print axioms nativeD5OriginalEndCechTriple_cocycle
#print axioms nativeD5OriginalEndCechTriple_cocycle_fromDeltaOne
end HigherReconstruction.D5ActualAffine
end
