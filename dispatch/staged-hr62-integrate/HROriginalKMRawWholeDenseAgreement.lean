import HROriginalKMRawUIntoSix

/-! Every original whole raw chart contains the exact same marked
dense Spec, whose two actual U/V landings in the native six scheme
are precisely the existing common gluing arrow. -/

open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMRawWholeDenseAgreement

open HROriginalKMRawUIntoSix HROriginalKMRawVNativeLanding HROriginalKMRawVNativeCommon
open HROriginalKMRawUCoverNative HROriginalKMRawUCoverNativeOpens HROriginalKMRawUVDenseNative HROriginalKMRawULandingPieces
open HROriginalSecondSixthGlue HROriginalFirstRefinement
open AlgebraicGeometry.Scheme.HROriginalKMTwoChartGlue
open OriginalRatioAmbient.HROriginalSecondVAtlasCommonGlued
universe u
variable (K : Type u) [Field K] [CharZero K]

attribute [local instance] oldCommonToVAtlas_open oldVDenseUToPu_open

def originalSixDenseLanding : Spec (CommRingCat.of (OldVDenseU K)) ⟶ literalSixChartScheme K :=
  oldCommonToVAtlas K ≫ includeChart (oldCommonToVAtlas K) (oldVDenseUToPu K) false

theorem originalRawVWhole_reads_dense (f : Fin 4 → Bool) :
    originalRawFrameDenseToClosure K true f ≫ originalRawVIntoSix K f = originalSixDenseLanding K := by
  rw [originalRawVIntoSix, ← Category.assoc, originalRawVIntoVAtlas_dense]
  rfl

theorem originalRawUWhole_reads_dense (f : Fin 4 → Bool) :
    originalRawFrameDenseToClosure K false f ≫ actualRawUIntoSix K f = originalSixDenseLanding K := by
  calc
    _ = (actualRawDenseToUV K f ≫ actualRawUVIncl K f) ≫ actualRawUIntoSix K f := by
      rw [actualRawDenseToUV_incl]
    _ = actualRawDenseToUV K f ≫ (actualRawUVToV K f ≫ originalRawVIntoSix K f) := by
      rw [Category.assoc]
      exact congrArg (fun z => actualRawDenseToUV K f ≫ z) (actualRawUIntoSix_reads K f false)
    _ = _ := by
      rw [← Category.assoc, actualRawDenseToUV_toV, originalRawVWhole_reads_dense]

#print axioms originalRawVWhole_reads_dense
#print axioms originalRawUWhole_reads_dense

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMRawWholeDenseAgreement
