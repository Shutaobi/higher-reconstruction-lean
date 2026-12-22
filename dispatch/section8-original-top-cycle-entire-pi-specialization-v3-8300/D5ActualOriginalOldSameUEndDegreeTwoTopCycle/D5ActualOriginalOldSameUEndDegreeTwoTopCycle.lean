import D5ActualOriginalOldSameUEndDegreeTwoRepresentation
import D5ActualOriginalEndCechTopCohTwoClass
import D5ActualNamedOldClosureCanonicalChosenUnit

/-! The original top-open cycle and representation interfaces. The
bundle remains the native chosen image of the same U. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u
abbrev NativeActualModuleCokernelColumnTwoSections
    {X : Scheme.{u}} {E : X.Modules}
    (P : @NativeActualModuleInjectiveCokernelColumn X E) (V : X.Opens) : Type u :=
  chartSections V (cokernel P.2.1.f)

variable (K : Type u) [Field K] [CharZero K]

open HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement

abbrev nativeD5OriginalOldSameUEndDegreeTwoTopOpen : (literalSixChartScheme K).Opens := ⊤

local notation "V₀" => nativeD5OriginalOldSameUEndDegreeTwoTopOpen K

abbrev NativeD5OriginalCechTopLocalSectionSurjective
    {M N : (literalSixChartScheme K).Modules} (q : M ⟶ N) (n : ℕ) : Prop :=
  NativeD5OriginalCechLocalSectionSurjective K V₀ q n

local instance : CommRing (chartRing V₀) :=
  show CommRing ((literalSixChartScheme K).presheaf.obj (op V₀) : Type u) from inferInstance

section TypedTop
variable (T : (literalSixChartScheme K).Modules)

abbrev NativeD5OriginalEndCechTopSectionTwo
    (P : @NativeActualModuleInjectiveCokernelColumn (literalSixChartScheme K)
      (@nativeActualMeetEndModuleSheaf (literalSixChartScheme K) T)) : Type u :=
  @NativeActualModuleCokernelColumnTwoSections (literalSixChartScheme K)
    (@nativeActualMeetEndModuleSheaf (literalSixChartScheme K) T) P V₀

def nativeD5OriginalEndCechTopRepresentsTwo
    (P : @NativeActualModuleInjectiveCokernelColumn (literalSixChartScheme K)
      (@nativeActualMeetEndModuleSheaf (literalSixChartScheme K) T))
    (z : NativeD5OriginalEndCechTopSectionTwo K T P)
    (c : LinearMap.ker (nativeD5OriginalEndSheafTopDifferential K T 2)) : Prop :=
  nativeD5OriginalCechDegreeTwoRepresentsOn K
    (E := @nativeActualMeetEndModuleSheaf (literalSixChartScheme K) T) P V₀ z c.val
end TypedTop

variable (U : (independentOldRawScheme K).Modules)

abbrev nativeD5OriginalOldSameUEndTopBundleTwo : (literalSixChartScheme K).Modules :=
  (nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U

local notation "T₀" => nativeD5OriginalOldSameUEndTopBundleTwo K U

abbrev NativeD5OriginalOldSameUEndTopCycleTwo :=
  LinearMap.ker (nativeD5OriginalEndSheafTopDifferential K T₀ 2)

abbrev NativeD5OriginalOldSameUEndTopSectionTwo :=
  NativeD5OriginalEndCechTopSectionTwo K T₀

abbrev nativeD5OriginalOldSameUEndDegreeTwoRepresents :=
  nativeD5OriginalEndCechTopRepresentsTwo K T₀

#print axioms NativeD5OriginalOldSameUEndTopCycleTwo
#print axioms nativeD5OriginalOldSameUEndDegreeTwoRepresents
end HigherReconstruction.D5ActualAffine
end
