import D5ActualInjectiveColumnFirstCokernelBoundary
import D5ActualNamedOldClosureIndependentCartan
import D5ActualOriginalCechCokernelSingletonLifts

/-! Specialize the selection and the local section lift to the actual
End sheaf of the original chosen U. Local acyclicity is read on the
same selected injective column, not on a replacement presentation. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas

universe u
variable (K : Type u) [Field K] [CharZero K] (U : (independentOldRawScheme K).Modules)

local notation "E₀" => nativeActualMeetEndModuleSheaf
  ((nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U)
local notation "W₀" => (⊤ : (literalSixChartScheme K).Opens)

def nativeD5OriginalOldSameUEnd_chooseInjectiveColumn
    [EnoughInjectives (literalSixChartScheme K).Modules] :
    NativeActualModuleInjectiveCokernelColumn E₀ :=
  nativeActualModuleChooseInjectiveCokernelColumn E₀

theorem nativeD5OriginalOldSameUEnd_localQuotientSurj_of_verticalAcyclic
    (P : NativeActualModuleInjectiveCokernelColumn E₀)
    (acyclic : ∀ s : Intersection 6 0,
      let W := nativeD5OriginalCechWindow K W₀ s.val
      Subsingleton (NativeActualModuleSectionsVerticalCohOne
        (op W) P.d₀ P.d₁ P.d₀_comp_d₁_zero)) :
    ∀ s : Intersection 6 0,
      let W := nativeD5OriginalCechWindow K W₀ s.val
      Function.Surjective (fun x : chartSections W P.1.J => (cokernel.π P.1.f).val.app (op W) x) := by
  intro s
  exact P.firstCokernelSections_surjective_of_verticalCohSubsingleton
    (op (nativeD5OriginalCechWindow K W₀ s.val)) (acyclic s)

#print axioms nativeD5OriginalOldSameUEnd_chooseInjectiveColumn
#print axioms nativeD5OriginalOldSameUEnd_localQuotientSurj_of_verticalAcyclic
end HigherReconstruction.D5ActualAffine
end
