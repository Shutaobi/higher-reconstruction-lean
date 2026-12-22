import D5ActualPublishedClosedFibreChartReadsOld
import D5ActualCompletedKappaOverOldOrigin

/-! Each of the six literal charts of the nonreduced κ fibre is the
native inverse image of that exact old chart used by the chosen-U
transport. Both sides are the original affine spectra; this does
not choose a new bundle or reduce the fibre. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre

open GenericDoubleRoot Weyl Singular
open HROriginalChartFieldFibre HROriginalKMPrincipalRingScheme
open HROriginalPublishedCompletedSixAtlas HROriginalPublishedCompletedOverPolynomial
open HROriginalKMCompletedAffineOverIndependentOld HROriginalKMSixCompletedAffineWirePullbacks
open HROriginalKMSixCompletedGlueTriple HROriginalKMSixArcPairPrincipal HROriginalKMSixCompletedToArc
open HROriginalKMSixArcToOld

universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem actualPublishedClosedFibreChart_originalOld_isPullback (a : Option (Fin 5)) :
    IsPullback (publishedCompletedNamedFibreChartIncl K c i hi (residue c) a)
      (exactSpecMap (originalChartFieldFibre_oldWireRead c (originalSixSurfaceWhole K a) i hi (residue c)))
      (actualCompletedKappaToIndependentOld K c i hi) (originalSixChartIntoIndependentOld K a) := by
  have hF := publishedCompletedNamedFibreChart_isPullback K c i hi (residue c) a
  have hC := publishedCompletedSixIncl_old_pullback K c i hi a
  have h := (hF.flip.paste_horiz hC.flip).flip
  have hread : publishedCompletedNamedFibreChart_toCompleted K c i hi (residue c) a ≫
        completedSixChartToOld K c i hi a =
      exactSpecMap (originalChartFieldFibre_oldWireRead c (originalSixSurfaceWhole K a) i hi (residue c)) :=
    actualOriginalFieldFibre_completed_reads_old c (originalSixSurfaceWhole K a) i hi (residue c)
  rw [hread] at h
  exact h

#print axioms actualPublishedClosedFibreChart_originalOld_isPullback

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
end
