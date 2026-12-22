import D5ActualOriginalOldSameUEndDegreeTwoTopCycle
import D5ActualOriginalOldSameUEndDegreeTwoReverseRepresentative

/-! The genuine reverse construction, specialized to the original top
open, with the explicit two local section-surjectivity inputs. -/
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

theorem nativeD5OriginalOldSameUEnd_degreeTwoRepresented
    (z : NativeD5OriginalOldSameUEndTopSectionTwo K U P) :
    ∃ c : NativeD5OriginalOldSameUEndTopCycleTwo K U,
      nativeD5OriginalOldSameUEndDegreeTwoRepresents K U P z c := by
  obtain ⟨a, b, c, hq, hδ, hj, hc⟩ :=
    nativeD5OriginalOldSameUEnd_degreeTwoReverseRepresentative K U P V₀ z singletons pairs
  have hclosed : nativeD5OriginalEndSheafTopDifferential K T₀ 2 c = 0 := hc
  let x : NativeD5OriginalOldSameUEndTopCycleTwo K U := ⟨c, hclosed⟩
  refine ⟨x, ?_⟩
  change nativeD5OriginalCechDegreeTwoRepresentsOn K P V₀ z c
  exact ⟨a, b, hq, hδ, hj⟩

#print axioms nativeD5OriginalOldSameUEnd_degreeTwoRepresented
end HigherReconstruction.D5ActualAffine
end
