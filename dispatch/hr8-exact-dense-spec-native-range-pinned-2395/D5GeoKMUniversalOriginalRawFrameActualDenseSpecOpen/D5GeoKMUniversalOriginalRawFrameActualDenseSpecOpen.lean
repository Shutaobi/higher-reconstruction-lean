import D5GeoKMUniversalOriginalRawFrameAffineClosureUniversal
import D5GeoKMUniversalOriginalRawUDensePrincipalOpen
import D5GeoKMUniversalOriginalRawVDensePrincipalOpen
import HROriginalKMPrincipalRingScheme

/-! The actual fixed dense graph Spec OldVDenseU is the literal
principal open P_u V or P_v U in *each whole original raw chart*.
The native dense map is the same morphism whose affine global
sections pullback is injective and whose closure is universal. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open AlgebraicGeometry CategoryTheory HROriginalKMPrincipalRingScheme W4Universal
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance originalRawDenseNativeSourceRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance originalRawDenseNativeTargetRing : CommRing (OldVDenseU K) :=
  inferInstanceAs (CommRing (Localization.Away (gCoeff K (MvPolynomial.X none))))
local instance originalRawDenseNativeCutRing (s : Bool) (f : Fin 4 → Bool) :
    CommRing (OriginalRawFrameClosureRing K s f) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K s f))

def originalRawDenseNativeDen (s : Bool) (f : Fin 4 → Bool) : OriginalRawFrameClosureRing K s f :=
  ActualGraphCut.cutRead (wholeRawSameSideBaseDense K s f)
    (MvPolynomial.C (if s then wholeOriginalVRawDenseScalar K else wholeOriginalURawDenseScalar K))

def originalRawDenseNativeEquiv (s : Bool) (f : Fin 4 → Bool) :
    Localization.Away (originalRawDenseNativeDen K s f) ≃+* OldVDenseU K := by
  cases s
  · exact wholeOriginalURawDenseOpenEquiv K f
  · exact wholeOriginalVRawDenseOpenEquiv K f

private theorem originalRawDenseNativeEquiv_mk (s : Bool) (f : Fin 4 → Bool) (a : FirstOriginalReciprocalRawFour K) :
    originalRawDenseNativeEquiv K s f
      (algebraMap (OriginalRawFrameClosureRing K s f) (Localization.Away (originalRawDenseNativeDen K s f))
        (ActualGraphCut.cutRead (wholeRawSameSideBaseDense K s f) a)) =
    wholeRawSameSideBaseDense K s f a := by
  cases s
  · exact wholeOriginalURawDenseOpenEquiv_read K f a
  · exact wholeOriginalVRawDenseOpenEquiv_read K f a

def originalRawDenseNativeRingRead (s : Bool) (f : Fin 4 → Bool) : OriginalRawFrameClosureRing K s f →+* OldVDenseU K :=
  (wholeRawSameSideBaseDense K s f).kerLift

theorem originalRawDenseNativeEquiv_reads (s : Bool) (f : Fin 4 → Bool) :
    (originalRawDenseNativeEquiv K s f).toRingHom.comp
      (algebraMap (OriginalRawFrameClosureRing K s f) (Localization.Away (originalRawDenseNativeDen K s f))) =
      originalRawDenseNativeRingRead K s f := by
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  intro a
  change originalRawDenseNativeEquiv K s f
      (algebraMap (OriginalRawFrameClosureRing K s f) (Localization.Away (originalRawDenseNativeDen K s f))
        (ActualGraphCut.cutRead (wholeRawSameSideBaseDense K s f) a)) =
    (wholeRawSameSideBaseDense K s f).kerLift (Ideal.Quotient.mk (RingHom.ker (wholeRawSameSideBaseDense K s f)) a)
  rw [RingHom.kerLift_mk]
  exact originalRawDenseNativeEquiv_mk K s f a

theorem originalRawFrameDense_open (s : Bool) (f : Fin 4 → Bool) :
    IsOpenImmersion (originalRawFrameDenseToClosure K s f) :=
  exactSpec_principalOpen (originalRawDenseNativeRingRead K s f) (originalRawDenseNativeDen K s f)
    (originalRawDenseNativeEquiv K s f) (originalRawDenseNativeEquiv_reads K s f)

theorem originalRawFrameDense_range (s : Bool) (f : Fin 4 → Bool) :
    Set.range (originalRawFrameDenseToClosure K s f).base =
      (↑(PrimeSpectrum.basicOpen (originalRawDenseNativeDen K s f)) :
        Set (PrimeSpectrum (OriginalRawFrameClosureRing K s f))) :=
  exactSpec_principalRange (originalRawDenseNativeRingRead K s f) (originalRawDenseNativeDen K s f)
    (originalRawDenseNativeEquiv K s f) (originalRawDenseNativeEquiv_reads K s f)

#print axioms originalRawDenseNativeEquiv_reads
#print axioms originalRawFrameDense_open
#print axioms originalRawFrameDense_range

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
