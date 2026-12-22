import D5ActualMeetEndModuleSheaf
import D5ActualOriginalCechSectionDifferentialSquare
import D5ActualPositiveCechExactFromTilting

/-! The literal positive cohomology object of the actual original
End sheaf. Its index n is cochain degree n+1, computed using the same
ordered section differential over the original top structure ring. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)

local instance : CommRing (chartRing (⊤ : (literalSixChartScheme K).Opens)) :=
  show CommRing ((literalSixChartScheme K).presheaf.obj
    (op (⊤ : (literalSixChartScheme K).Opens)) : Type u) from inferInstance

abbrev nativeD5OriginalEndSheafTopDifferential (n : ℕ) :=
  nativeD5OriginalCechSectionDifferential K (nativeActualMeetEndModuleSheaf T) ⊤ n

def nativeD5OriginalEndSheafTopPositiveCoh (n : ℕ) :=
  Coh (nativeD5OriginalEndSheafTopDifferential K T n)
    (nativeD5OriginalEndSheafTopDifferential K T (n + 1))

theorem nativeD5OriginalEndSheafTopPositiveCoh_index (n : ℕ) :
    positive (nativeD5OriginalEndSheafTopDifferential K T 0)
      (fun k => nativeD5OriginalEndSheafTopDifferential K T (k + 1)) n =
    nativeD5OriginalEndSheafTopPositiveCoh K T n := by
  cases n with
  | zero => rfl
  | succ n => rfl

theorem nativeD5OriginalEndSheafTopDifferential_exact_of_positive (n : ℕ)
    (h : Subsingleton (nativeD5OriginalEndSheafTopPositiveCoh K T n)) :
    Function.Exact (nativeD5OriginalEndSheafTopDifferential K T n)
      (nativeD5OriginalEndSheafTopDifferential K T (n + 1)) :=
  actualExact_from_cohomology_subsingleton
    (nativeD5OriginalCechSectionDifferential_square K (nativeActualMeetEndModuleSheaf T) ⊤ n) h

#print axioms nativeD5OriginalEndSheafTopPositiveCoh_index
#print axioms nativeD5OriginalEndSheafTopDifferential_exact_of_positive
end HigherReconstruction.D5ActualAffine
end
