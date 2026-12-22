import HROriginalKMRawUIntoSix
import HROriginalKMRawVNativeSurface
import HROriginalKMRawUVNativeSurface
import HROriginalKMRawUVPrimeMark
import D5GeoKMUniversalOriginalWholeRawUSixthPuSurface

/-! Both independent pieces of the original raw U frame respect
the same genuine wire Surface; hence its full native glued U map
also respects the exact original contraction map. -/

open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMRawUNativeSurface

open HROriginalWireBase HROriginalFirstWire HROriginalSecondSixthGlue HROriginalSecondChartOriginalSurface
open HROriginalKMSixChartSurfaceRingDiagram HROriginalKMPrincipalRingScheme RawProjectiveMixedSwitch
open HROriginalKMRawUIntoSix HROriginalKMRawULandingPieces HROriginalKMRawUCoverNative HROriginalKMRawUCoverNativeOpens
open HROriginalKMRawVNativeSurface HROriginalKMRawUVPrimeMark
universe u
variable (K : Type u) [Field K] [CharZero K] (f : Fin 4 → Bool)

local instance exactNativeRawAmbient : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance exactNativeRawFrame (s : Bool) (g : Fin 4 → Bool) :
    CommRing (OriginalRawFrameClosureRing K s g) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K s g))

theorem originalRawUVLanding_native_surface :
    actualRawUVLanding K f ≫ (literalSixChartToFirst K ≫ toOriginalHypersurface K) =
      actualRawUVIncl K f ≫ exactSpecMap (originalWholeRawGraphSurfaceRead K false f) := by
  unfold actualRawUVLanding
  rw [Category.assoc, originalRawVIntoSix_native_surface, actualRawUVToV_reads]
  simp only [actualRawUVIncl, exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun k => Spec.map (CommRingCat.ofHom k)) (actualRawUVNativeSurface_reads K f).symm

theorem originalRawUPuLanding_native_surface :
    actualRawUPuLanding K f ≫ (literalSixChartToFirst K ≫ toOriginalHypersurface K) =
      actualRawUPuIncl K f ≫ exactSpecMap (originalWholeRawGraphSurfaceRead K false f) := by
  have h : literalSixChartIncl K none ≫ (literalSixChartToFirst K ≫ toOriginalHypersurface K) =
      exactSpecMap (originalSixthSurfaceScalar K) := (originalSixChartRing_actual_projection K none).symm
  rw [actualRawUPuLanding, Category.assoc, h]
  simp only [actualRawUPuToSixth, actualRawUPuIncl, exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    originalWholeRawUSixthPuSurface_commutes, originalSixthAlternateSurfaceRead, originalOldUPuSurfaceRead_eq_namedSixth]

theorem originalRawUIntoSix_native_surface :
    actualRawUIntoSix K f ≫ (literalSixChartToFirst K ≫ toOriginalHypersurface K) =
      exactSpecMap (originalWholeRawGraphSurfaceRead K false f) := by
  apply (actualRawUCover K f).hom_ext
  intro b
  change actualRawUCoverIncl K f b ≫ (actualRawUIntoSix K f ≫ (literalSixChartToFirst K ≫ toOriginalHypersurface K)) =
      actualRawUCoverIncl K f b ≫ exactSpecMap (originalWholeRawGraphSurfaceRead K false f)
  rw [← Category.assoc, actualRawUIntoSix_reads]
  cases b
  · exact originalRawUVLanding_native_surface K f
  · exact originalRawUPuLanding_native_surface K f

#print axioms originalRawUVLanding_native_surface
#print axioms originalRawUPuLanding_native_surface
#print axioms originalRawUIntoSix_native_surface

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMRawUNativeSurface
