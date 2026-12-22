import D5GeoKMOriginalMvPolynomialPushoutUniverses
import D5GeoKMOriginalPrincipalPairEpi
import HROriginalKMNativeSpecPushout
import HROriginalKMMarkedAffineProductRead

/-! The actual freely polynomial affine chart commutes with specified
base change. Use the pinned independent-universe polynomial pushout
at the true identity-side coefficient square, then apply true Spec. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedAffineProduct
open HROriginalKMPrincipalRingScheme HROriginalKMNativeSpecPushout
open HigherReconstruction.D5Contact.HROriginalMvPolynomialPushoutUniverses
open HigherReconstruction.D5Contact.HROriginalPrincipalPairEpi
universe u
variable {R B : Type u} [CommRing R] [CommRing B] (I : Type) (s : R →+* B)

private theorem freePolynomial_coeffPushout :
    IsPushout (CommRingCat.ofHom (RingHom.id R)) (CommRingCat.ofHom s)
      (CommRingCat.ofHom s) (𝟙 (CommRingCat.of B)) :=
  pushoutOfEpiFactor (𝟙 (CommRingCat.of R)) (CommRingCat.ofHom s) (CommRingCat.ofHom s) (Category.id_comp _)

theorem freePolynomial_baseChange_isPushout :
    IsPushout (CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial I R)) (CommRingCat.ofHom s)
      (CommRingCat.ofHom (MvPolynomial.map s : MvPolynomial I R →+* MvPolynomial I B))
      (CommRingCat.ofHom (MvPolynomial.C : B →+* MvPolynomial I B)) :=
  originalPolynomialPushout I (freePolynomial_coeffPushout s)

theorem freePolynomial_baseChange_isPullback :
    IsPullback (exactSpecMap (MvPolynomial.map s : MvPolynomial I R →+* MvPolynomial I B))
      (markedAffineToBase B I) (markedAffineToBase R I) (exactSpecMap s) :=
  nativeSpec_of_ring_pushout (freePolynomial_baseChange_isPushout I s).flip

#print axioms freePolynomial_baseChange_isPushout
#print axioms freePolynomial_baseChange_isPullback
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedAffineProduct
