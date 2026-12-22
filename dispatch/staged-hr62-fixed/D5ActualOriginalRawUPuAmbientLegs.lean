import HROriginalKMIndependentOldRawIso
import HROriginalKMOriginalRawGraphIntoAmbient
import HROriginalKMRawAmbientFiveFactorGlobal

/-! The exact Pu piece of the literal old U frame meets the
independent old ambient by its actual raw affine chart map.
Composing with each of the five marked projective legs uses
the original ambient restriction, before comparing any weights. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas HROriginalKMRawUIntoSix HROriginalKMRawUCoverNative
open HROriginalKMRawULandingPieces HROriginalKMRawUCoverNativeOpens
open HROriginalKMOriginalRawAmbientGlue HROriginalKMOriginalRawGraphIntoAmbient
open HROriginalKMRawAllExactPullbacks HROriginalRawAmbientFiveFactor
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem actualRawUPuLanding_originalAmbient (f : Fin 4 → Bool) :
    (actualRawUPuLanding K f ≫ (nativeToIndependentOldRawIso K).hom) ≫ independentOldRawInAmbient K =
      actualRawUPuIncl K f ≫ originalRawFrameToGluedAmbient K (false, f) := by
  rw [Category.assoc, nativeToIndependentOldRawIso_ambient]
  change rawUCoverLanding K f true ≫ originalRawGraphToGluedAmbient K =
    actualRawUCoverIncl K f true ≫ originalRawFrameToGluedAmbient K (false, f)
  rw [← actualRawUIntoSix_reads K f true, Category.assoc]
  exact congrArg (fun q => actualRawUCoverIncl K f true ≫ q)
    (originalRawGraphToGluedAmbient_reads K (false, f))

theorem actualRawUPuLanding_originalLine (f : Fin 4 → Bool) (j : Option (Fin 4)) :
    ((actualRawUPuLanding K f ≫ (nativeToIndependentOldRawIso K).hom) ≫ independentOldRawInAmbient K) ≫
      rawAmbientToLine K j =
    actualRawUPuIncl K f ≫ originalRawFrameClosureInclusion K false f ≫
      rawChartToLine K (asOriginalRawProjectiveFrame (false, f)) j := by
  rw [actualRawUPuLanding_originalAmbient]
  simp only [originalRawFrameToGluedAmbient, Category.assoc, rawAmbientToLine_on_chart]

#print axioms actualRawUPuLanding_originalAmbient
#print axioms actualRawUPuLanding_originalLine
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
