import D5ActualPublishedKappaOldCechSupportReindex
import D5ActualPublishedClosedFibreOldWindowScalar
import D5ActualAtlasEval
import Mathlib.Tactic.Abel

/-! In the actual old-U sections, reversal of a pair through the
sixth chart negates its signed difference, and this choice produces
the same degree-two boundary on the actual mixed triple face.
The restrictions are the very same old scheme restrictions. -/
open AlgebraicGeometry CategoryTheory Opposite
noncomputable section

namespace HigherReconstruction.D5ActualAffine

open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas HROriginalPublishedNamedFibre

universe u
variable (K : Type u) [Field K] [CharZero K]
variable (U : (independentOldRawScheme K).Modules)

private def nativeD5KappaOldSameURestriction
    {I J : Finset (Option (Fin 5))} (h : I ⊆ J) :
    chartSections (actualOldKappaFiniteWindow K I) U →+
      chartSections (actualOldKappaFiniteWindow K J) U :=
  (U.val.map (homOfLE (actualOldKappaFiniteWindow_le K h)).op).hom.toAddMonoidHom

theorem nativeD5PublishedKappaOldSameU_crossAugmented_sign (a : Fin 5)
    (z₀ : chartSections (actualOldKappaFiniteWindow K {none}) U)
    (zₐ : chartSections (actualOldKappaFiniteWindow K {some a}) U) :
    let J : Finset (Option (Fin 5)) := {none, some a}
    let r₀ := nativeD5KappaOldSameURestriction K U (I := {none}) (J := J) (by simp [J])
    let rₐ := nativeD5KappaOldSameURestriction K U (I := {some a}) (J := J) (by simp [J])
    r₀ z₀ - rₐ zₐ = -(rₐ zₐ - r₀ z₀) :=
  (neg_sub _ _).symm

theorem nativeD5PublishedKappaOldSameU_mixedTriple_sign (a b : Fin 5)
    (z₀ₐ : chartSections (actualOldKappaFiniteWindow K {none, some a}) U)
    (z₀ᵦ : chartSections (actualOldKappaFiniteWindow K {none, some b}) U)
    (zₐᵦ : chartSections (actualOldKappaFiniteWindow K {some a, some b}) U) :
    let J : Finset (Option (Fin 5)) := {none, some a, some b}
    let r₀ₐ := nativeD5KappaOldSameURestriction K U (I := {none, some a}) (J := J) (by simp [J])
    let r₀ᵦ := nativeD5KappaOldSameURestriction K U (I := {none, some b}) (J := J) (by simp [J])
    let rₐᵦ := nativeD5KappaOldSameURestriction K U (I := {some a, some b}) (J := J) (by simp [J])
    r₀ᵦ (-z₀ᵦ) - r₀ₐ (-z₀ₐ) + rₐᵦ zₐᵦ = rₐᵦ zₐᵦ - r₀ᵦ z₀ᵦ + r₀ₐ z₀ₐ := by
  simp only [map_neg]
  abel

#print axioms nativeD5PublishedKappaOldSameU_crossAugmented_sign
#print axioms nativeD5PublishedKappaOldSameU_mixedTriple_sign

end HigherReconstruction.D5ActualAffine
end
