import D5ActualOriginalOldSameUOrderedAnchorRange
import D5ActualPublishedClosedFibreOldWindows
import D5ActualOriginalCechWindowAnchor
import D5ActualAtlasFiniteIntersectionPreimage

/-! The exact old window of the original Fin6 signed coefficient
is the corresponding finite face on the old side of the nonreduced
closed-fibre comparison. The support labels are explicitly sent
by nativeD5SixChartIndex, not identified as ordered tuples. -/
open AlgebraicGeometry CategoryTheory
noncomputable section

namespace HigherReconstruction.D5ActualAffine

open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas
open HROriginalPublishedNamedFibre

universe u
variable (K : Type u) [Field K] [CharZero K]

theorem nativeD5OriginalOldSameUOldWindow_eq_originalKappaFinite (s : Finset (Fin 6)) :
    nativeD5OriginalOldSameUOldWindow K (nativeD5OriginalCechWindow K ⊤ s) =
      actualOldKappaFiniteWindow K (s.image nativeD5SixChartIndex) := by
  calc
    _ = nativeAtlasFiniteIntersection
        (fun a => nativeD5OriginalOldSameUOldWindow K (nativeD5OriginalSixOrderedAtlas K a)) s := by
      simp only [nativeD5OriginalCechWindow, top_inf_eq, nativeD5OriginalOldSameUOldWindow_oneIso,
        nativeAtlasFiniteIntersection_preimage]
    _ = _ := by
      rw [actualOldKappaFiniteWindow, Finset.inf_image, nativeAtlasFiniteIntersection]
      apply Finset.inf_congr rfl
      intro a _
      apply SetLike.coe_injective
      ext y
      exact nativeD5OriginalOldSameUOldWindow_anchor_range K a y

#print axioms nativeD5OriginalOldSameUOldWindow_eq_originalKappaFinite

end HigherReconstruction.D5ActualAffine
end
