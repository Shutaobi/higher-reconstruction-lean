import D5ActualPublishedClosedFibreNamedWindowsHomFaithful
import D5ActualOriginalKarMarkedChoice

/-! For the actual old marked U, the given families of restrictions
of j and p descend to exactly the original two arrows, uniquely.
Existence uses those literal maps, not any new bundle or local frame.
This is not object-level descent for the closed-fibre module. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas HROriginalPublishedNamedFibre
universe u

variable {K : Type u} [Field K] [CharZero K]
variable {U : (independentOldRawScheme K).Modules} (D : NativeActualOriginalKarMarkedChoice U)
local notation "O₀" => nativeStructureModule (independentOldRawScheme K)

theorem nativeD5OriginalKappaOldMarkedUnit_unique_from_chartRestrictions :
    ∃! j : O₀ ⟶ U, ∀ (a : Option (Fin 5)) (V : (independentOldRawScheme K).Opens),
      V ≤ actualOldKappaChartWindow K a →
        j.val.app (op V) = D.unit.val.app (op V) :=
  ⟨D.unit, fun _ _ _ => rfl, fun _ h => actualOldKappaSixWindows_hom_ext K h⟩

theorem nativeD5OriginalKappaOldMarkedProjection_unique_from_chartRestrictions :
    ∃! p : U ⟶ O₀, ∀ (a : Option (Fin 5)) (V : (independentOldRawScheme K).Opens),
      V ≤ actualOldKappaChartWindow K a →
        p.val.app (op V) = D.projection.val.app (op V) :=
  ⟨D.projection, fun _ _ _ => rfl, fun _ h => actualOldKappaSixWindows_hom_ext K h⟩

#print axioms nativeD5OriginalKappaOldMarkedUnit_unique_from_chartRestrictions
#print axioms nativeD5OriginalKappaOldMarkedProjection_unique_from_chartRestrictions
end HigherReconstruction.D5ActualAffine
end
