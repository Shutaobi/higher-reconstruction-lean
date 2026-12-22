import D5ActualRelativeSectionUnitAffineLiftRestriction
import D5ActualPublishedLiteralTimeUnitOriginalWindows

/-! On the actual old-to-published-completed route, the two affine
linear lifts have the same restriction on the original ordered
faces. The inclusion on the target is the inverse of that very
old face inclusion, not a separate atlas morphism. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas HROriginalPublishedIndependentArc HROriginalPublishedIndependentCompleted

universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)
local notation "f₀" => publishedIndependentCompletedToArc K c i hi ≫ publishedIndependentArcToOld K c i hi

private abbrev oldLiftFace (s : Finset (Fin 6)) :=
  nativeAtlasFiniteIntersection (nativeD5IndependentOldOrderedAtlas K) s

private theorem completedLiftFace_le {s t : Finset (Fin 6)} (h : s ⊆ t) :
    f₀ ⁻¹ᵁ (oldLiftFace K t) ≤ f₀ ⁻¹ᵁ (oldLiftFace K s) := by
  intro x hx
  change (f₀).base x ∈ oldLiftFace K s
  have hx' : (f₀).base x ∈ oldLiftFace K t := hx
  exact nativeAtlasFiniteIntersection_subset (nativeD5IndependentOldOrderedAtlas K) h hx'

variable {s t : Finset (Fin 6)}
local notation "Wₛ" => oldLiftFace K s
local notation "Wₜ" => oldLiftFace K t
local notation "Vₛ" => f₀ ⁻¹ᵁ Wₛ
local notation "Vₜ" => f₀ ⁻¹ᵁ Wₜ

theorem nativeD5PublishedOldToCompleted_affineUnitLifts_readFace
    {U : (independentOldRawScheme K).Modules}
    {T P : (publishedIndependentCompleted K c i hi).Modules}
    (η : NativeActualRelativeSectionUnit f₀ U T)
    (ξ : NativeActualRelativeSectionUnit f₀ U P) (h : s ⊆ t)
    (bc : η.IsActualAffineBaseChange Wₛ)
    (L : chartSections Vₛ T →ₗ[chartRing Vₛ] chartSections Vₛ P)
    (L' : chartSections Vₜ T →ₗ[chartRing Vₜ] chartSections Vₜ P)
    (reads : ∀ x : chartSections Wₛ U, L (η.nat.app (op Wₛ) x) = ξ.nat.app (op Wₛ) x)
    (reads' : ∀ x : chartSections Wₜ U, L' (η.nat.app (op Wₜ) x) = ξ.nat.app (op Wₜ) x)
    (x : chartSections Vₛ T) :
    nativeActualSectionsRestriction Vₛ Vₜ (completedLiftFace_le K c i hi h) P (L x) =
      L' (nativeActualSectionsRestriction Vₛ Vₜ (completedLiftFace_le K c i hi h) T x) :=
  NativeActualRelativeSectionUnit.affineUnitLifts_readRestriction
    (nativeAtlasFiniteIntersection_subset (nativeD5IndependentOldOrderedAtlas K) h)
    (completedLiftFace_le K c i hi h) η ξ bc L L' reads reads' x

#print axioms nativeD5PublishedOldToCompleted_affineUnitLifts_readFace
end HigherReconstruction.D5ActualAffine
end
