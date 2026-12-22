import D5ActualOriginalEndCechOrderedCohomologyOne

/-! The checked equivalence of the named degree-one cohomology types
evaluates on a raw quotient element by the exact two casts. No
kernel representative is needed to check this transport. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)

def nativeD5OriginalEndCechDegreeOneRawUnderlyingEquiv :
    NativeD5EndCechRawCohOne K T ≃ NativeD5EndCechOrderedRawCohOne K T :=
  @AddEquiv.toEquiv _ _ (nativeD5EndCechRawCohOneAdd K T)
    (nativeD5EndCechOrderedRawCohOneAdd K T) (nativeD5OriginalEndCechDegreeOneRawAddEquiv K T)

theorem nativeD5OriginalEndCechOrderedDegreeOneEquiv_atRaw (y : NativeD5EndCechRawCohOne K T) :
    (nativeD5OriginalEndCechOrderedDegreeOneUnderlyingEquiv K T).toFun
        (cast (nativeD5EndCechNamedCohOne_eq_raw K T).symm y) =
      cast (nativeD5EndCechOrderedNamedCohOne_eq_raw K T).symm
        ((nativeD5OriginalEndCechDegreeOneRawUnderlyingEquiv K T).toFun y) :=
  actualTypeTransportAddEquiv_atCast
    (nativeD5EndCechNamedCohOne_eq_raw K T) (nativeD5EndCechOrderedNamedCohOne_eq_raw K T)
    (nativeD5EndCechRawCohOneAdd K T) (nativeD5EndCechOrderedRawCohOneAdd K T)
    (nativeD5OriginalEndCechDegreeOneRawAddEquiv K T) y

#print axioms nativeD5OriginalEndCechDegreeOneRawUnderlyingEquiv
#print axioms nativeD5OriginalEndCechOrderedDegreeOneEquiv_atRaw
end HigherReconstruction.D5ActualAffine
end
