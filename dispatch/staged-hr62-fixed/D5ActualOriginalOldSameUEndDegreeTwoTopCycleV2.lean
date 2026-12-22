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
    (P : NativeActualModuleInjectiveCokernelColumn E) (V : X.Opens) : Type u :=
  chartSections V (cokernel P.2.1.f)

variable (K : Type u) [Field K] [CharZero K]

open HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement

abbrev nativeD5OriginalOldSameUEndDegreeTwoTopOpen : (literalSixChartScheme K).Opens := ⊤

local notation "V₀" => nativeD5OriginalOldSameUEndDegreeTwoTopOpen K

abbrev NativeD5OriginalCechTopLocalSectionSurjective
    {M N : (literalSixChartScheme K).Modules} (q : M ⟶ N) (n : ℕ) : Prop :=
  NativeD5OriginalCechLocalSectionSurjective K V₀ q n

variable (U : (independentOldRawScheme K).Modules)

abbrev nativeD5OriginalOldSameUEndTopBundleTwo : (literalSixChartScheme K).Modules :=
  (nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U

local notation "T₀" => nativeD5OriginalOldSameUEndTopBundleTwo K U

local instance : CommRing (chartRing V₀) :=
  show CommRing ((literalSixChartScheme K).presheaf.obj (op V₀) : Type u) from inferInstance

abbrev NativeD5OriginalOldSameUEndTopCycleTwo :=
  LinearMap.ker (nativeD5OriginalEndSheafTopDifferential K T₀ 2)

variable (P : NativeActualModuleInjectiveCokernelColumn (nativeActualMeetEndModuleSheaf T₀))

abbrev NativeD5OriginalOldSameUEndTopSectionTwo : Type u :=
  @NativeActualModuleCokernelColumnTwoSections (literalSixChartScheme K)
    (nativeActualMeetEndModuleSheaf T₀) P V₀

def nativeD5OriginalOldSameUEndDegreeTwoRepresents
    (z : NativeD5OriginalOldSameUEndTopSectionTwo K U P)
    (c : NativeD5OriginalOldSameUEndTopCycleTwo K U) : Prop :=
  nativeD5OriginalCechDegreeTwoRepresentsOn K
    (E := nativeActualMeetEndModuleSheaf T₀) P V₀ z c.val

#print axioms NativeD5OriginalOldSameUEndTopCycleTwo
#print axioms nativeD5OriginalOldSameUEndDegreeTwoRepresents
end HigherReconstruction.D5ActualAffine
end
