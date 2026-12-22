import D5ActualIndependentOldZeroCartanScheme

/-! The old zero geometry is the actual Cartesian origin fibre of the
original Cartan family, not merely a cover on which Cartan atoms vanish. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas HROriginalKMOriginalCartanBase HROriginalKMPrincipalRingScheme
universe u
variable (K : Type u) [Field K] [CharZero K]

abbrev independentOldZeroCartanToField :
    independentOldZeroCartanScheme K ⟶ Spec (CommRingCat.of K) :=
  independentOldZeroCartanToBase K ≫ exactSpecMap (originalWireZeroCartanConstant K)

theorem independentOldZeroCartan_overOriginalCartan :
    IsPullback (independentOldZeroCartanToOld K) (independentOldZeroCartanToField K)
      (independentOldRawWireProjection K ≫ exactSpecMap (originalBToSurface K))
      (exactSpecMap (originalCartanOrigin K)) :=
  (independentOldZeroCartan_isPullback K).paste_vert (originalWireZeroCartan_isPullback K)

#print axioms independentOldZeroCartan_overOriginalCartan
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
