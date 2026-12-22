import D5ActualOriginalEndCechNamedClassesOne
import D5ActualOriginalEndCechOrderedNamedRawComparisonOne

/-! The equivalence of the actual named degree-one quotients sends
the actual native class of x to the class of the same ordered e₁(x).
This composes the raw-representative read with the two exact casts. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)

local instance : CommRing (chartRing (⊤ : (literalSixChartScheme K).Opens)) :=
  show CommRing ((literalSixChartScheme K).presheaf.obj
    (op (⊤ : (literalSixChartScheme K).Opens)) : Type u) from inferInstance

local notation "dN" => nativeD5OriginalEndSheafTopDifferential K T
local notation "D₁" => nativeD5OriginalEndCechBoundarySubmoduleOne K T
local notation "D₂" => nativeD5OriginalEndCechOrderedBoundarySubmoduleOne K T
local notation "eZ" => nativeD5OriginalEndCechOrderedCycleOne K T

theorem nativeD5OriginalEndCechOrderedDegreeOneEquiv_mk (x : LinearMap.ker (dN 1)) :
    let a := nativeD5EndCechNamedCohOneClass K T x
    let b := nativeD5EndCechOrderedNamedCohOneClass K T (eZ x)
    (nativeD5OriginalEndCechOrderedDegreeOneUnderlyingEquiv K T).toFun a = b := by
  let y : NativeD5EndCechRawCohOne K T := Submodule.Quotient.mk (p := D₁) x
  have hr : (nativeD5OriginalEndCechDegreeOneRawUnderlyingEquiv K T).toFun y =
      Submodule.Quotient.mk (p := D₂) (eZ x) :=
    nativeD5OriginalEndCechDegreeOneRawAddEquiv_mk K T x
  exact (nativeD5OriginalEndCechOrderedDegreeOneEquiv_atRaw K T y).trans
    (congrArg (cast (nativeD5EndCechOrderedNamedCohOne_eq_raw K T).symm) hr)

#print axioms nativeD5OriginalEndCechOrderedDegreeOneEquiv_mk
end HigherReconstruction.D5ActualAffine
end
