import D5ActualOriginalOldSameUEndDegreeTwoCokernel
import D5ActualOriginalCechPrimitiveVerticalGlue

/-! The second primitive gives a unique section of the actual second
cokernel. Both local primitives belong to the same original End column. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement

universe u
variable (K : Type u) [Field K] [CharZero K] (U : (independentOldRawScheme K).Modules)

local notation "E₀" => nativeActualMeetEndModuleSheaf
  ((nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U)

variable (P : NativeActualModuleInjectiveCokernelColumn E₀)
variable (V : (literalSixChartScheme K).Opens)

theorem nativeD5OriginalOldSameUEnd_degreeTwoSecondCokernel_glue
    (b : NativeD5OriginalCechSectionSlots K P.1.J V 1)
    (a : NativeD5OriginalCechSectionSlots K P.2.1.J V 0)
    (ha : nativeD5OriginalCechSectionDifferential K P.2.1.J V 0 a =
      nativeD5OriginalCechCochainsOnMorphism K P.d₀ V 1 b) :
    ∃! z : chartSections V (cokernel P.2.1.f),
      nativeD5OriginalCechSectionAugmentation K (cokernel P.2.1.f) V z =
        nativeD5OriginalCechCochainsOnMorphism K (cokernel.π P.2.1.f) V 0 a :=
  nativeD5OriginalCechPrimitiveVerticalGlue K V P.2.1.f (cokernel.π P.2.1.f)
    (cokernel.condition P.2.1.f)
    (nativeD5OriginalCechCochainsOnMorphism K (cokernel.π P.1.f) V 1 b) a
    (ha.trans (nativeD5OriginalOldSameUEnd_degreeTwoFirstCokernel_verticalRead K U P V b).symm)

#print axioms nativeD5OriginalOldSameUEnd_degreeTwoSecondCokernel_glue
end HigherReconstruction.D5ActualAffine
end
