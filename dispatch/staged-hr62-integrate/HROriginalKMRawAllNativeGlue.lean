import HROriginalKMRawUNativeSurface
import HROriginalKMRawWholeDenseAgreement
import HROriginalKMRawOriginalCoversSix
import HROriginalKMRawNativeMixedPair
import HROriginalKMNamedSixFaithfulTarget

/-! Each actual original raw graph overlap has two real transition
legs into the native six scheme. They coincide as scheme morphisms,
not just at the common generic point. These lemmas assert compatibility
of the entire raw diagram; exact target intersection is a separate step. -/

open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMRawAllNativeGlue

open HROriginalKMSpecAtlasFaithfulAgreement HROriginalKMNamedSixFaithfulTarget HROriginalKMPrincipalRingScheme
open HROriginalKMRawVNativeSurface HROriginalKMRawUNativeSurface HROriginalKMRawWholeDenseAgreement HROriginalKMRawOriginalCoversSix
open HROriginalKMRawNativeSamePair HROriginalKMRawNativeMixedPair HROriginalSecondSixthGlue
open RawProjectiveMixedSwitch UniversalResidual
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance exactNativeRawAmbient : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance exactNativeRawFrame (s : Bool) (g : Fin 4 → Bool) :
    CommRing (OriginalRawFrameClosureRing K s g) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K s g))

theorem actualRawFrameIntoSix_native_surface (s : Bool) (f : Fin 4 → Bool) :
    actualRawFrameIntoSix K s f ≫ originalSixWireProjection K =
      exactSpecMap (originalWholeRawGraphSurfaceRead K s f) := by
  cases s
  · exact originalRawUIntoSix_native_surface K f
  · exact originalRawVIntoSix_native_surface K f

theorem actualRawFrameIntoSix_reads_dense (s : Bool) (f : Fin 4 → Bool) :
    originalRawFrameDenseToClosure K s f ≫ actualRawFrameIntoSix K s f = originalSixDenseLanding K := by
  cases s
  · exact originalRawUWhole_reads_dense K f
  · exact originalRawVWhole_reads_dense K f

private theorem checkNativeRawOverlap {P : CommRingCat.{u}} {s t : Bool} {f g : Fin 4 → Bool}
    (l : Spec P ⟶ originalRawFrameClosureSpec K s f) (r : Spec P ⟶ originalRawFrameClosureSpec K t g)
    (ρ : P ⟶ CommRingCat.of (OldVDenseU K)) (hρ : Function.Injective ρ.hom)
    (hl : Spec.map ρ ≫ l = originalRawFrameDenseToClosure K s f)
    (hr : Spec.map ρ ≫ r = originalRawFrameDenseToClosure K t g)
    (hSurface : l ≫ exactSpecMap (originalWholeRawGraphSurfaceRead K s f) =
      r ≫ exactSpecMap (originalWholeRawGraphSurfaceRead K t g)) :
    l ≫ actualRawFrameIntoSix K s f = r ≫ actualRawFrameIntoSix K t g := by
  apply affineSource_maps_agree (originalSixPairFaithfulTarget K) _ _
    _ ρ hρ _
  · simp only [Category.assoc, actualRawFrameIntoSix_native_surface, hSurface]
  · rw [← Category.assoc (Spec.map ρ) l, hl, ← Category.assoc (Spec.map ρ) r, hr,
      actualRawFrameIntoSix_reads_dense, actualRawFrameIntoSix_reads_dense]

theorem originalRawSamePairNativeGlue (s : Bool) (f g : Fin 4 → Bool) (J : Finset (Fin 4))
    (h : originalVFrameDiff g f ⊆ J) :
    rawSamePairLeft K s f J ≫ actualRawFrameIntoSix K s f =
      rawSamePairRight K s f g J h ≫ actualRawFrameIntoSix K s g := by
  exact checkNativeRawOverlap K _ _ (CommRingCat.ofHom (rawSamePairDenseRing K s f J))
    (rawSamePairDenseRing_injective K s f J) (rawSamePairDense_left K s f J)
    (rawSamePairDense_right K s f g J h) ((rawSamePairSurface_left K s f J).trans (rawSamePairSurface_right K s f g J h).symm)

theorem originalRawMixedPairNativeGlue (s t : Bool) (f g : Fin 4 → Bool) (J : Finset (Fin 4))
    (h : originalVFrameDiff g f ⊆ J) :
    rawMixedPairLeft K s f J ≫ actualRawFrameIntoSix K s f =
      rawMixedPairRight K s t f g J h ≫ actualRawFrameIntoSix K t g := by
  exact checkNativeRawOverlap K _ _ (CommRingCat.ofHom (rawMixedPairDenseRing K s f J))
    (rawMixedPairDenseRing_injective K s f J) (rawMixedPairDense_left K s f J)
    (rawMixedPairDense_right K s t f g J h) ((rawMixedPairSurface_left K s f J).trans (rawMixedPairSurface_right K s t f g J h).symm)

#print axioms actualRawFrameIntoSix_native_surface
#print axioms actualRawFrameIntoSix_reads_dense
#print axioms originalRawSamePairNativeGlue
#print axioms originalRawMixedPairNativeGlue

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMRawAllNativeGlue
