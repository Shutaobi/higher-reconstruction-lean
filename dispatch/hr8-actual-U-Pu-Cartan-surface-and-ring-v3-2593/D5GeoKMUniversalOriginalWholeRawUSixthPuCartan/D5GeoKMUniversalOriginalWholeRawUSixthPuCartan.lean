import D5GeoKMUniversalOriginalWholeRawUSixthPuSurface

/-! The original Cartan parameter morphism into the raw U frame, then
the actual P_u alternate sixth ring, is the same fixed old sixth
Cartan scalar: no relabeling or changing the base for later arc pullback. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open HROriginalKMOriginalCartanBase HROriginalKMSecondCartanBase HROriginalSecondChartOriginalSurface
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem originalWholeRawUSixthPuCartan_commutes (f : Fin 4 → Bool) :
    (originalWholeRawUSixthPuRead K f).comp
      ((originalWholeRawGraphSurfaceRead K false f).comp (originalBToSurface K)) =
    (algebraMap (OldUPrincipal K) (SixthActualAlternateLocalization K (actualSixthRelativeFrameFlip f))).comp
      (oldUPuBScalar K) := by
  let A := SixthActualAlternateLocalization K (actualSixthRelativeFrameFlip f)
  let aP : OldUPrincipal K →+* A := algebraMap (OldUPrincipal K) A
  apply RingHom.ext
  intro b
  let x := originalBToSurface K b
  change originalWholeRawUSixthPuRead K f (originalWholeRawGraphSurfaceRead K false f x) = aP (oldUPuBScalar K b)
  calc
    _ = originalSixthAlternateSurfaceRead K (actualSixthRelativeFrameFlip f) x :=
      DFunLike.congr_fun (originalWholeRawUSixthPuSurface_commutes K f) x
    _ = aP (originalSixthSurfaceScalar K x) :=
      congrArg aP (DFunLike.congr_fun (originalOldUPuSurfaceRead_eq_namedSixth K) x)
    _ = _ := congrArg aP (DFunLike.congr_fun (originalSixthSurfaceScalar_Cartan K) b)

#print axioms originalWholeRawUSixthPuCartan_commutes

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
