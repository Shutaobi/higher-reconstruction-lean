import D5ActualCechNamedQuotientTypeTransport
import D5ActualOriginalEndCechOrderedRawQuotientAddOne

/-! The named cohomology carriers have the original quotient addition.
This is an explicit dictionary, not a new module structure or a
global instance for an opaque type. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)

theorem nativeD5EndCechNamedCohOne_eq_raw :
    nativeD5OriginalEndSheafTopPositiveCoh K T 0 = NativeD5EndCechRawCohOne K T := by
  delta nativeD5OriginalEndSheafTopPositiveCoh
  rfl

theorem nativeD5EndCechOrderedNamedCohOne_eq_raw :
    nativeD5OriginalEndCechOrderedPositiveCoh K T 0 = NativeD5EndCechOrderedRawCohOne K T := by
  delta nativeD5OriginalEndCechOrderedPositiveCoh
  rfl

def nativeD5EndCechNamedCohOneAdd : Add (nativeD5OriginalEndSheafTopPositiveCoh K T 0) :=
  actualTypeTransportAdd (nativeD5EndCechNamedCohOne_eq_raw K T)
    (nativeD5EndCechRawCohOneAdd K T)

def nativeD5EndCechOrderedNamedCohOneAdd : Add (nativeD5OriginalEndCechOrderedPositiveCoh K T 0) :=
  actualTypeTransportAdd (nativeD5EndCechOrderedNamedCohOne_eq_raw K T)
    (nativeD5EndCechOrderedRawCohOneAdd K T)

#print axioms nativeD5EndCechNamedCohOne_eq_raw
#print axioms nativeD5EndCechOrderedNamedCohOne_eq_raw
#print axioms nativeD5EndCechNamedCohOneAdd
#print axioms nativeD5EndCechOrderedNamedCohOneAdd
end HigherReconstruction.D5ActualAffine
end
