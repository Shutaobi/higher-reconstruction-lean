import D5ActualOriginalEndCechOrderedCycleOne

/-! The underlying equivalence of the two literal cycle quotients,
before the additive structure is transported across either named
cohomology type. Its representative read is the same e₁. -/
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
local notation "dO" => nativeD5OriginalEndCechOrderedDifferentialLinear K T
local notation "D₁" => nativeD5OriginalEndCechBoundarySubmoduleOne K T
local notation "D₂" => nativeD5OriginalEndCechOrderedBoundarySubmoduleOne K T
local notation "eZ" => nativeD5OriginalEndCechOrderedCycleOne K T

abbrev NativeD5EndCechRawCohOne := LinearMap.ker (dN 1) ⧸ D₁

abbrev NativeD5EndCechOrderedRawCohOne := LinearMap.ker (dO 1) ⧸ D₂

def nativeD5OriginalEndCechDegreeOneRawEquiv :
    NativeD5EndCechRawCohOne K T ≃ NativeD5EndCechOrderedRawCohOne K T :=
  @Quotient.congr _ _ (Submodule.quotientRel D₁) (Submodule.quotientRel D₂)
    (eZ).toEquiv (nativeD5OriginalEndCechOrderedCycleOne_relation K T)

theorem nativeD5OriginalEndCechDegreeOneRawEquiv_mk (x : LinearMap.ker (dN 1)) :
    nativeD5OriginalEndCechDegreeOneRawEquiv K T (Submodule.Quotient.mk (p := D₁) x) =
      Submodule.Quotient.mk (p := D₂) (eZ x) := rfl

#print axioms nativeD5OriginalEndCechDegreeOneRawEquiv
#print axioms nativeD5OriginalEndCechDegreeOneRawEquiv_mk
end HigherReconstruction.D5ActualAffine
end
