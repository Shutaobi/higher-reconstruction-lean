import D5ActualWholeCentralToOriginalWireZero
import D5ActualIndependentOldZeroCartanScheme

/-! The whole completed time-zero surface is the literal base change
of the old independent zero-Cartan geometry. The comparison preserves
the actual projections to the independently constructed old graph and
to the exact affine zero-Cartan ring. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalPublishedCentralCut HROriginalKMPrincipalRingScheme
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

def publishedWholeCentralToOldZero :
    publishedCompletedCentralSurface K c i hi ⟶ independentOldZeroCartanScheme K :=
  (independentOldZeroCartan_isPullback K).lift (publishedWholeCentralToOld K c i hi)
    (publishedCompletedCentralSurface_toCentral K c i hi ≫
      exactSpecMap (originalWireZeroToWholeCentralRing c i hi)) (by
        simpa only [Category.assoc] using (publishedWholeCentral_overWire_through_origin c i hi).w)

theorem publishedWholeCentralToOldZero_reads_old :
    publishedWholeCentralToOldZero K c i hi ≫ independentOldZeroCartanToOld K =
      publishedWholeCentralToOld K c i hi :=
  (independentOldZeroCartan_isPullback K).lift_fst _ _ _

theorem publishedWholeCentralToOldZero_reads_base :
    publishedWholeCentralToOldZero K c i hi ≫ independentOldZeroCartanToBase K =
      publishedCompletedCentralSurface_toCentral K c i hi ≫
        exactSpecMap (originalWireZeroToWholeCentralRing c i hi) :=
  (independentOldZeroCartan_isPullback K).lift_snd _ _ _

theorem publishedWholeCentral_oldZero_isPullback :
    IsPullback (publishedWholeCentralToOldZero K c i hi)
      (publishedCompletedCentralSurface_toCentral K c i hi)
      (independentOldZeroCartanToBase K)
      (exactSpecMap (originalWireZeroToWholeCentralRing c i hi)) := by
  have outer : IsPullback
      (publishedWholeCentralToOldZero K c i hi ≫ independentOldZeroCartanToOld K)
      (publishedCompletedCentralSurface_toCentral K c i hi)
      (HROriginalKMIndependentOldRawAtlas.independentOldRawWireProjection K)
      (exactSpecMap (originalWireZeroToWholeCentralRing c i hi) ≫
        exactSpecMap (originalWireZeroCartanQuotient K)) := by
    rw [publishedWholeCentralToOldZero_reads_old]
    exact publishedWholeCentral_overWire_through_origin c i hi
  exact outer.of_right (publishedWholeCentralToOldZero_reads_base K c i hi)
    (independentOldZeroCartan_isPullback K)

#print axioms publishedWholeCentralToOldZero_reads_old
#print axioms publishedWholeCentralToOldZero_reads_base
#print axioms publishedWholeCentral_oldZero_isPullback
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
