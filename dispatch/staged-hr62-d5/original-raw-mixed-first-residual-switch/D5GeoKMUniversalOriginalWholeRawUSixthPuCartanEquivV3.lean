import D5GeoKMUniversalOriginalWholeRawUSixthPuCartan

/-! The actual comparison of the two rings for every raw u chart
at P_u preserves the marked Cartan base in both directions. The
source scalar is localization of the raw graph's own scalar, while
the target scalar is localization of the independent named sixth
chart's scalar. No first wire coordinate V is inverted here. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open HROriginalKMOriginalCartanBase HROriginalKMSecondCartanBase
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance originalRawUPuCartanAmbientRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)

local instance originalRawUPuCartanGraphRing (f : Fin 4 → Bool) :
    CommRing (OriginalRawFrameClosureRing K false f) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K false f))

abbrev OriginalRawUPuRing (f : Fin 4 → Bool) := Localization.Away (originalWholeRawUSixthPuMark K f)

def originalRawUPuCartan (f : Fin 4 → Bool) :
    OriginalParameters K →+* OriginalRawUPuRing K f :=
  (algebraMap (OriginalRawFrameClosureRing K false f) (OriginalRawUPuRing K f)).comp
    ((originalWholeRawGraphSurfaceRead K false f).comp (originalBToSurface K))

def originalUPuAlternateCartan (f : Fin 4 → Bool) :
    OriginalParameters K →+* SixthActualAlternateLocalization K (actualSixthRelativeFrameFlip f) :=
  (algebraMap (OldUPrincipal K) (SixthActualAlternateLocalization K (actualSixthRelativeFrameFlip f))).comp
    (oldUPuBScalar K)

theorem originalWholeRawUSixthPuEquiv_reads_Cartan (f : Fin 4 → Bool) (b : OriginalParameters K) :
    originalWholeRawUSixthPuEquiv K f (originalRawUPuCartan K f b) = originalUPuAlternateCartan K f b :=
  DFunLike.congr_fun (originalWholeRawUSixthPuCartan_commutes K f) b

theorem originalWholeRawUSixthPuEquiv_symm_reads_Cartan (f : Fin 4 → Bool) (b : OriginalParameters K) :
    (originalWholeRawUSixthPuEquiv K f).symm (originalUPuAlternateCartan K f b) = originalRawUPuCartan K f b := by
  let e := originalWholeRawUSixthPuEquiv K f
  exact ((congrArg e.symm (originalWholeRawUSixthPuEquiv_reads_Cartan K f b)).symm).trans
    (e.symm_apply_apply (originalRawUPuCartan K f b))

def originalWholeRawUSixthPuCartanEquiv (f : Fin 4 → Bool) :
    letI : Algebra (OriginalParameters K) (OriginalRawUPuRing K f) := (originalRawUPuCartan K f).toAlgebra
    letI : Algebra (OriginalParameters K) (SixthActualAlternateLocalization K (actualSixthRelativeFrameFlip f)) :=
      (originalUPuAlternateCartan K f).toAlgebra
    OriginalRawUPuRing K f ≃ₐ[OriginalParameters K] SixthActualAlternateLocalization K (actualSixthRelativeFrameFlip f) := by
  letI : Algebra (OriginalParameters K) (OriginalRawUPuRing K f) := (originalRawUPuCartan K f).toAlgebra
  letI : Algebra (OriginalParameters K) (SixthActualAlternateLocalization K (actualSixthRelativeFrameFlip f)) :=
    (originalUPuAlternateCartan K f).toAlgebra
  change OriginalRawUPuRing K f ≃ₐ[OriginalParameters K] SixthActualAlternateLocalization K (actualSixthRelativeFrameFlip f)
  exact
    { (originalWholeRawUSixthPuEquiv K f) with
      commutes' := originalWholeRawUSixthPuEquiv_reads_Cartan K f }

#print axioms originalWholeRawUSixthPuEquiv_reads_Cartan
#print axioms originalWholeRawUSixthPuEquiv_symm_reads_Cartan
#print axioms originalWholeRawUSixthPuCartanEquiv

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
