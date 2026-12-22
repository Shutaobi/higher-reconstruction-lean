import D5ActualPublishedCompletedCentralSurface
import HROriginalKMPublishedIndependentCompleted

/-! The whole actual time-zero surface is also the actual pullback
of the independently realized old raw graph over the same
precomposition of the time quotient, complete contraction and
first marked arc maps. This is not the κ exceptional scheme fibre. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalPublishedIndependentCompleted HROriginalPublishedIndependentArc HROriginalPublishedCentralCut
open HROriginalKMIndependentOldRawAtlas HROriginalKMSixCompletedCartesian
open HROriginalKMOriginalWireArcEquation HROriginalKMPrincipalRingScheme
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

abbrev publishedWholeCentralToOld :
    publishedCompletedCentralSurface K c i hi ⟶ independentOldRawScheme K :=
  publishedCompletedCentralSurface_toGraph K c i hi ≫
    publishedIndependentCompletedToArc K c i hi ≫ publishedIndependentArcToOld K c i hi

theorem publishedWholeCentral_overWire_isPullback :
    IsPullback (publishedWholeCentralToOld K c i hi)
      (publishedCompletedCentralSurface_toCentral K c i hi)
      (independentOldRawWireProjection K)
      (publishedCompletedCentralBaseMap K c ≫
        originalSixCompletedAdicMap K c ≫ exactSpecMap (wireToAffineArc c i hi)) :=
  (publishedCompletedCentralSurface_isPullback K c i hi).paste_horiz
    (publishedIndependentCompleted_overWire_isPullback K c i hi)

#print axioms publishedWholeCentral_overWire_isPullback
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
