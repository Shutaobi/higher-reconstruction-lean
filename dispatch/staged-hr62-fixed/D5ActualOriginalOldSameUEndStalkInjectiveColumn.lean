import D5ActualSchemeModulesEnoughInjectives
import D5ActualOriginalOldSameUEndInjectiveDegreeOneExactPrefixV5

/-! The first three presentation choices are now concrete for the
same original End(T₀), T₀ the literal transport of the supplied old U.
Each chosen target is the actual point product of stalk-injective
modules, and both quotients are the original categorical cokernels.
No assertion about exactness after taking sections or RΓ is made. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas
universe u

variable (K : Type u) [Field K] [CharZero K] (U : (independentOldRawScheme K).Modules)

local notation "E₀" => nativeActualMeetEndModuleSheaf
  (NativeD5NamedOldGraphInput.nativeChosenBundle (nativeD5IndependentOldActualGraphInput K) U)

def nativeD5OriginalOldSameUEndStalkInjectiveColumn :
    NativeActualModuleInjectiveCokernelColumn E₀ :=
  let p₀ := nativeActualSchemeModuleInjectivePresentation E₀
  let p₁ := nativeActualSchemeModuleInjectivePresentation (cokernel p₀.f)
  let p₂ := nativeActualSchemeModuleInjectivePresentation (cokernel p₁.f)
  ⟨p₀, p₁, p₂⟩

theorem nativeD5OriginalOldSameUEndStalkInjectiveColumn_zero_restrict_surjective
    {V W : (literalSixChartScheme K).Opensᵒᵖ} (f : V ⟶ W) :
    Function.Surjective
      ((nativeD5OriginalOldSameUEndStalkInjectiveColumn K U).1.J.val.presheaf.map f) :=
  nativeActualSchemeStalkPointProductSheaf_map_surjective
    (fun x => (nativeActualSchemeModuleStalkPresentation E₀ x).J) f

#print axioms nativeD5OriginalOldSameUEndStalkInjectiveColumn
#print axioms nativeD5OriginalOldSameUEndStalkInjectiveColumn_zero_restrict_surjective
end HigherReconstruction.D5ActualAffine
end
