import HROriginalKMIndependentOldRawIsoOverWire
import D5ActualCompletedKappaOverOldOrigin

/-! A genuine native chart at the fixed original Wire closed point
lands in the actual completed κ fibre, via the already checked
independent old comparison over exactly that Wire. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open GenericDoubleRoot Weyl Singular HROriginalPublishedNamedFibre
open HROriginalKMIndependentOldRawAtlas HROriginalKMNamedSixFaithfulTarget HROriginalSecondSixthGlue
open HROriginalKMClosedWireOrigin HROriginalKMPrincipalRingScheme
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i^2 = -1)
variable {Z : Scheme.{u}} (a : Z ⟶ literalSixChartScheme K) (b : Z ⟶ Spec (CommRingCat.of K))

def actualNativeWallOriginLift
    (h : a ≫ originalSixWireProjection K = b ≫ exactSpecMap (originalWireClosedScalar K c i hi)) :
    Z ⟶ publishedCompletedFieldFibre K c i hi (residue c) :=
  (actualCompletedKappa_overWire_through_oldOrigin K c i hi).lift
    (a ≫ (nativeToIndependentOldRawIso K).hom) b (by
      rw [Category.assoc, nativeToIndependentOldRawIso_over_wire, actualCompletedKappa_origin_base_reads]
      exact h)

variable (h : a ≫ originalSixWireProjection K = b ≫ exactSpecMap (originalWireClosedScalar K c i hi))

theorem actualNativeWallOriginLift_reads_old :
    actualNativeWallOriginLift K c i hi a b h ≫ actualCompletedKappaToIndependentOld K c i hi =
      a ≫ (nativeToIndependentOldRawIso K).hom :=
  (actualCompletedKappa_overWire_through_oldOrigin K c i hi).lift_fst _ _ _

theorem actualNativeWallOriginLift_reads_field :
    actualNativeWallOriginLift K c i hi a b h ≫ publishedCompletedFieldFibre_toField K c i hi (residue c) = b :=
  (actualCompletedKappa_overWire_through_oldOrigin K c i hi).lift_snd _ _ _

#print axioms actualNativeWallOriginLift_reads_old
#print axioms actualNativeWallOriginLift_reads_field
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
