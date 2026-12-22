import D5ActualAtlasSelectedFrameLocality
import D5ActualAtlasSelectedFrameMark
import D5ActualAtlasFinitePrincipalIntersections

/-! An ordered face s ⊆ t acts on genuine sections of the same original
T. The frames are required for this pair with the same labels; no claim
that a single choice of frame trivializes every intersection is made. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u v
variable {X : Scheme.{u}} {I : Type v} [Fintype I] [DecidableEq I]
variable {m : ℕ} {T : X.Modules}

theorem nativeActualOrderedFreeFrameFace_marked_localizes
    (U : Fin m → X.Opens) {s t : Finset (Fin m)} (hst : s ⊆ t)
    (F : NativeActualFreeFrame I T (nativeAtlasFiniteIntersection U s))
    (G : NativeActualFreeFrame I T (nativeAtlasFiniteIntersection U t))
    (reads : NativeActualFreeFrameFaceReads (nativeAtlasFiniteIntersection_subset U hst) F G)
    (j : nativeStructureModule X ⟶ T) (p : T ⟶ nativeStructureModule X) (e₀ : T ⟶ T)
    (originalMark : p ≫ j = e₀) (i₀ : I)
    (mark : NativeActualFreeFrameMarked (nativeAtlasFiniteIntersection U s) F j p i₀)
    (S : Submonoid (chartRing (nativeAtlasFiniteIntersection U s)))
    (ringLoc :
      let V := nativeAtlasFiniteIntersection U s
      let W := nativeAtlasFiniteIntersection U t
      let h := nativeAtlasFiniteIntersection_subset U hst
      letI : Algebra (chartRing V) (chartRing W) := (X.presheaf.map (homOfLE h).op).hom.toAlgebra
      IsLocalization S (chartRing W)) :
    let V := nativeAtlasFiniteIntersection U s
    let W := nativeAtlasFiniteIntersection U t
    let h := nativeAtlasFiniteIntersection_subset U hst
    letI : Module (chartRing V) (chartSections W T) := nativeActualSectionModule V W h T
    IsLocalizedModule S (show chartSections V T →ₗ[chartRing V] chartSections W T from
      nativeActualSectionsRestriction V W h T) ∧
    NativeActualFreeFrameMarked W G j p i₀ ∧
    (∀ x : chartSections W T, G (evalLinear W T e₀ x) = Pi.single i₀ (G x i₀)) := by
  let h := nativeAtlasFiniteIntersection_subset U hst
  have next := nativeActualFreeFrameMarked_restrict h F G j p i₀ mark reads
  exact ⟨nativeActualFreeFrameFaceReads_localizes h F G reads S ringLoc, next,
    nativeActualFreeFrameMarked_projector_read G j p e₀ originalMark i₀ next⟩

#print axioms nativeActualOrderedFreeFrameFace_marked_localizes
end HigherReconstruction.D5ActualAffine
end
