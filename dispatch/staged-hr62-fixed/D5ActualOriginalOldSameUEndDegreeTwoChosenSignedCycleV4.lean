import D5ActualOriginalOldSameUEndDegreeTwoTopRepresented

/-! Choose the actual original signed representative. The reverse
argument z corresponds to the section -z in the verified signed read. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement
universe u
variable (K : Type u) [Field K] [CharZero K] (U : (independentOldRawScheme K).Modules)
local notation "T₀" => nativeD5OriginalOldSameUEndTopBundleTwo K U
local notation "V₀" => nativeD5OriginalOldSameUEndDegreeTwoTopOpen K
variable (P : @NativeActualModuleInjectiveCokernelColumn (literalSixChartScheme K)
  (@nativeActualMeetEndModuleSheaf (literalSixChartScheme K) T₀))
variable (singletons : NativeD5OriginalCechTopLocalSectionSurjective K
  (M := P.2.1.J) (N := cokernel P.2.1.f) (cokernel.π P.2.1.f) 0)
variable (pairs : NativeD5OriginalCechTopLocalSectionSurjective K
  (M := P.1.J) (N := cokernel P.1.f) (cokernel.π P.1.f) 1)

def nativeD5OriginalOldSameUEndDegreeTwoChosenSignedCycle
    (z : NativeD5OriginalOldSameUEndTopSectionTwo K U P) :
    NativeD5OriginalOldSameUEndTopCycleTwo K U :=
  Classical.choose (nativeD5OriginalOldSameUEnd_degreeTwoRepresented K U P singletons pairs (-z))

theorem nativeD5OriginalOldSameUEnd_degreeTwoChosenSignedCycle_spec
    (z : NativeD5OriginalOldSameUEndTopSectionTwo K U P) :
    nativeD5OriginalOldSameUEndDegreeTwoRepresents K U P (-z)
      (nativeD5OriginalOldSameUEndDegreeTwoChosenSignedCycle K U P singletons pairs z) :=
  Classical.choose_spec (nativeD5OriginalOldSameUEnd_degreeTwoRepresented K U P singletons pairs (-z))

def nativeD5OriginalOldSameUEndDegreeTwoSignedClassOfSection
    (z : NativeD5OriginalOldSameUEndTopSectionTwo K U P) :
    nativeD5OriginalEndSheafTopPositiveCoh K T₀ 1 :=
  nativeD5OriginalEndCechTopCohTwoClass K T₀
    (nativeD5OriginalOldSameUEndDegreeTwoChosenSignedCycle K U P singletons pairs z)

#print axioms nativeD5OriginalOldSameUEnd_degreeTwoChosenSignedCycle_spec
#print axioms nativeD5OriginalOldSameUEndDegreeTwoSignedClassOfSection
end HigherReconstruction.D5ActualAffine
end
