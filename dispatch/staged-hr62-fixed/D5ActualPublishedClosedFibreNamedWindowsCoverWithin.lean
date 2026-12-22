import D5ActualIndependentOldWireSixCover
import D5ActualPublishedClosedFibreOldWindows
import HROriginalKMPublishedCompletedNamedFibreCover

/-! The literal six old windows and the six windows on the
scheme-theoretic closed fibre cover every subopen by intersection.
These are the actual affine chart images, not a surrogate site. -/
noncomputable section
open AlgebraicGeometry CategoryTheory

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
open GenericDoubleRoot Weyl Singular
open HROriginalKMIndependentOldRawAtlas HROriginalKMCompletedAffineOverIndependentOld
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem actualOldKappaSixWindows_cover_within (V : (independentOldRawScheme K).Opens) :
    V ≤ ⨆ a : Option (Fin 5), V ⊓ actualOldKappaChartWindow K a := by
  intro x hx
  obtain ⟨a, y, hy⟩ := independentOldWireSixCover_points K x
  have hr : x ∈ actualOldKappaChartWindow K a := by
    change x ∈ Set.range (originalSixChartIntoIndependentOld K a).base
    exact ⟨y, hy⟩
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨a, hx, hr⟩

variable (c i : K) (hi : i ^ 2 = -1)
local notation "Fκ" => publishedCompletedFieldFibre K c i hi (residue c)

theorem actualPublishedKappaSixWindows_cover_within (V : Fκ.Opens) :
    V ≤ ⨆ a : Option (Fin 5), V ⊓ publishedClosedFibreFiniteOpen K c i hi {a} := by
  intro x hx
  obtain ⟨a, y, hy⟩ := publishedCompletedNamedFibreChart_cover K c i hi (residue c) x
  have hr : x ∈ publishedClosedFibreFiniteOpen K c i hi {a} := by
    rw [publishedClosedFibreFiniteOpen, Finset.inf_singleton]
    change x ∈ Set.range (publishedCompletedNamedFibreChartIncl K c i hi (residue c) a).base
    exact ⟨y, hy⟩
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨a, hx, hr⟩

#print axioms actualOldKappaSixWindows_cover_within
#print axioms actualPublishedKappaSixWindows_cover_within
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
end
