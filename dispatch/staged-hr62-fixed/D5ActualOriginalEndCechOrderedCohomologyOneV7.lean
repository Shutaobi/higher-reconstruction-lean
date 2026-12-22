import D5ActualOriginalEndCechNamedQuotientAddOne

/-! Explicit additive equivalence of the two actual named degree-one
cohomology types. Both additions were fixed independently by the
literal cycle quotients. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)

def nativeD5OriginalEndCechOrderedDegreeOneEquiv :
    @AddEquiv
      (nativeD5OriginalEndSheafTopPositiveCoh K T 0)
      (nativeD5OriginalEndCechOrderedPositiveCoh K T 0)
      (nativeD5EndCechNamedCohOneAdd K T)
      (nativeD5EndCechOrderedNamedCohOneAdd K T) :=
  actualTypeTransportAddEquiv
    (nativeD5EndCechNamedCohOne_eq_raw K T) (nativeD5EndCechOrderedNamedCohOne_eq_raw K T)
    (nativeD5EndCechRawCohOneAdd K T) (nativeD5EndCechOrderedRawCohOneAdd K T)
    (nativeD5OriginalEndCechDegreeOneRawAddEquiv K T)

def nativeD5OriginalEndCechOrderedDegreeOneUnderlyingEquiv :
    nativeD5OriginalEndSheafTopPositiveCoh K T 0 ≃ nativeD5OriginalEndCechOrderedPositiveCoh K T 0 :=
  @AddEquiv.toEquiv _ _ (nativeD5EndCechNamedCohOneAdd K T) (nativeD5EndCechOrderedNamedCohOneAdd K T)
    (nativeD5OriginalEndCechOrderedDegreeOneEquiv K T)

#print axioms nativeD5OriginalEndCechOrderedDegreeOneEquiv
#print axioms nativeD5OriginalEndCechOrderedDegreeOneUnderlyingEquiv
end HigherReconstruction.D5ActualAffine
end
