import D5ActualRelativeSectionUnitCanonicalFactor
import D5ActualRelativeSectionUnitAffineFactor
import D5ActualPublishedLiteralTimeUnitOriginalWindows

/-! The singleton certificate for the actual time arrow follows
from the same original composite unit into the given central
sheaf. Neither a new central sheaf nor an independent affine
certificate for the time arrow is supplied. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalPublishedIndependentArc HROriginalPublishedIndependentCompleted HROriginalPublishedCentralCut
open HROriginalKMIndependentOldRawAtlas
universe u

variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)
variable {U : (independentOldRawScheme K).Modules}
variable {T : (publishedIndependentCompleted K c i hi).Modules}
variable {T' : (publishedCompletedCentralSurface K c i hi).Modules}

local notation "f" => publishedIndependentCompletedToArc K c i hi ≫ publishedIndependentArcToOld K c i hi
local notation "g" => publishedCompletedCentralSurface_toGraph K c i hi

theorem nativeD5PublishedCentral_canonicalLastFactor_singleton
    (η : NativeActualRelativeSectionUnit f U T)
    (ξ : NativeActualRelativeSectionUnit (g ≫ f) U T')
    (hη : η.IsCanonicalPullbackUnit) (a : Fin 6)
    (hs : η.IsActualAffineBaseChange (nativeD5IndependentOldOrderedAtlas K a))
    (hc : ξ.IsActualAffineBaseChange (nativeD5IndependentOldOrderedAtlas K a)) :
    (η.canonicalLastFactor ξ hη).IsActualAffineBaseChange
      (nativeAtlasFiniteIntersection (nativeD5PublishedCompletedOrderedAtlas K c i hi) {a}) := by
  let W := nativeD5IndependentOldOrderedAtlas K a
  let θ := η.canonicalLastFactor ξ hη
  have same : η.alongComposite θ = ξ := η.alongComposite_canonicalLastFactor ξ hη
  have compTensor : (η.alongComposite θ).IsActualAffineBaseChange W := same.symm ▸ hc
  have tailTensor : θ.IsActualAffineBaseChange (f ⁻¹ᵁ W) :=
    η.isActualAffineBaseChange_of_alongComposite θ W hs compTensor
  change θ.IsActualAffineBaseChange
    (({a} : Finset (Fin 6)).inf (nativeD5PublishedCompletedOrderedAtlas K c i hi))
  rw [Finset.inf_singleton, nativeD5PublishedCompletedOrderedAtlas_old_inverse K c i hi a]
  exact tailTensor

#print axioms nativeD5PublishedCentral_canonicalLastFactor_singleton
end HigherReconstruction.D5ActualAffine
end
