import D5ActualOriginalEndCechOrderedCohomologyOne
import D5ActualCechTransportToFunAtCast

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

def nativeD5OriginalEndCechDegreeOneEvalNamedRaw (y : NativeD5EndCechRawCohOne K T) :
    nativeD5OriginalEndCechOrderedPositiveCoh K T 0 :=
  (nativeD5OriginalEndCechOrderedDegreeOneUnderlyingEquiv K T).toFun
    (@cast (NativeD5EndCechRawCohOne K T) (nativeD5OriginalEndSheafTopPositiveCoh K T 0)
      (nativeD5EndCechNamedCohOne_eq_raw K T).symm y)

def nativeD5OriginalEndCechDegreeOneEvalCastRaw (y : NativeD5EndCechRawCohOne K T) :
    nativeD5OriginalEndCechOrderedPositiveCoh K T 0 :=
  @cast (NativeD5EndCechOrderedRawCohOne K T) (nativeD5OriginalEndCechOrderedPositiveCoh K T 0)
    (nativeD5EndCechOrderedNamedCohOne_eq_raw K T).symm
    ((nativeD5OriginalEndCechDegreeOneRawUnderlyingEquiv K T).toFun y)

theorem nativeD5OriginalEndCechOrderedDegreeOneEquiv_atRaw (y : NativeD5EndCechRawCohOne K T) :
    @Eq (nativeD5OriginalEndCechOrderedPositiveCoh K T 0)
      (nativeD5OriginalEndCechDegreeOneEvalNamedRaw K T y)
      (nativeD5OriginalEndCechDegreeOneEvalCastRaw K T y) := by
  delta nativeD5OriginalEndCechDegreeOneEvalNamedRaw nativeD5OriginalEndCechDegreeOneEvalCastRaw
  delta nativeD5OriginalEndCechOrderedDegreeOneUnderlyingEquiv
    nativeD5OriginalEndCechDegreeOneRawUnderlyingEquiv
  delta nativeD5OriginalEndCechOrderedDegreeOneEquiv
    nativeD5EndCechNamedCohOneAdd nativeD5EndCechOrderedNamedCohOneAdd
  exact @actualTypeTransportAddEquiv_toFunAtCast
    (nativeD5OriginalEndSheafTopPositiveCoh K T 0) (NativeD5EndCechRawCohOne K T)
    (nativeD5OriginalEndCechOrderedPositiveCoh K T 0) (NativeD5EndCechOrderedRawCohOne K T)
    (nativeD5EndCechNamedCohOne_eq_raw K T) (nativeD5EndCechOrderedNamedCohOne_eq_raw K T)
    (nativeD5EndCechRawCohOneAdd K T) (nativeD5EndCechOrderedRawCohOneAdd K T)
    (nativeD5OriginalEndCechDegreeOneRawAddEquiv K T) y

#print axioms nativeD5OriginalEndCechDegreeOneRawUnderlyingEquiv
#print axioms nativeD5OriginalEndCechOrderedDegreeOneEquiv_atRaw
end HigherReconstruction.D5ActualAffine
end
