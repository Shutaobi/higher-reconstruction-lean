import D5ActualKMPrintedOldClosureCartesianAtlas

/-! The printed closure charts use the two literal old overlap arrows.
Both affine-ambient reads are preserved, and the original overlap
itself is the actual pullback of the printed chart inclusions. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas HROriginalKMRawAllExactPullbacks
universe u
variable (K : Type u) [Field K] [CharZero K]

def originalKMPrintedOldRawPairLeft (a b : OriginalPublishedFrameIndex) :
    originalPublishedRawPair K a.1 b.1 a.2 b.2 ⟶ originalKMPrintedOldRawFrameSpec K a :=
  originalPublishedRawPair_left K a.1 b.1 a.2 b.2 ≫
    (originalKMPrintedOldRawFrameSchemeIso K a).hom

def originalKMPrintedOldRawPairRight (a b : OriginalPublishedFrameIndex) :
    originalPublishedRawPair K a.1 b.1 a.2 b.2 ⟶ originalKMPrintedOldRawFrameSpec K b :=
  originalPublishedRawPair_right K a.1 b.1 a.2 b.2 ≫
    (originalKMPrintedOldRawFrameSchemeIso K b).hom

theorem originalKMPrintedOldRawPair_ambient (a b : OriginalPublishedFrameIndex) :
    originalKMPrintedOldRawPairLeft K a b ≫ originalKMPrintedOldRawFrameIntoAmbient K a =
      originalPublishedRawPair_left K a.1 b.1 a.2 b.2 ≫ originalRawFrameClosureInclusion K a.1 a.2 ∧
    originalKMPrintedOldRawPairRight K a b ≫ originalKMPrintedOldRawFrameIntoAmbient K b =
      originalPublishedRawPair_right K a.1 b.1 a.2 b.2 ≫ originalRawFrameClosureInclusion K b.1 b.2 := by
  constructor
  · rw [originalKMPrintedOldRawPairLeft, Category.assoc, originalKMPrintedOldRawFrameSchemeIso_ambient]
  · rw [originalKMPrintedOldRawPairRight, Category.assoc, originalKMPrintedOldRawFrameSchemeIso_ambient]

theorem originalKMPrintedOldRawPair_cartesian (a b : OriginalPublishedFrameIndex) :
    IsPullback (originalKMPrintedOldRawPairLeft K a b) (originalKMPrintedOldRawPairRight K a b)
      (originalKMPrintedOldRawFrameIncl K a) (originalKMPrintedOldRawFrameIncl K b) := by
  refine (independentOldRawSchemePair K a b).of_iso (Iso.refl _)
    (originalKMPrintedOldRawFrameSchemeIso K a) (originalKMPrintedOldRawFrameSchemeIso K b)
    (Iso.refl _) ?_ ?_ ?_ ?_
  · rw [Iso.refl_hom, Category.id_comp]
    rfl
  · rw [Iso.refl_hom, Category.id_comp]
    rfl
  · rw [Iso.refl_hom, Category.comp_id, originalKMPrintedOldRawFrameIncl, Iso.hom_inv_id_assoc]
  · rw [Iso.refl_hom, Category.comp_id, originalKMPrintedOldRawFrameIncl, Iso.hom_inv_id_assoc]

#print axioms originalKMPrintedOldRawPair_ambient
#print axioms originalKMPrintedOldRawPair_cartesian
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
