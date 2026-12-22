import HROriginalKMOriginalRawGraphOverPolynomial
import HROriginalKMSpecSurjectionMono

/-! In the genuine original polynomial base the actual wire surface
is the quotient by its actual defining equation. Cancellation
uses the actual scheme monomorphism, not pointwise injectivity. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMOriginalRawAmbientOverPolynomial
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMSpecSurjectionMono
universe u

theorem nativeD5OriginalWireSurfaceToPolynomial_mono (K : Type u) [Field K] :
    Mono (originalWireSurfaceToPolynomial K) := by
  let q : CommRingCat.of (HROriginalWireBase.Raw K) ⟶
      CommRingCat.of (HROriginalWireBase.Surface K) :=
    CommRingCat.ofHom (Ideal.Quotient.mk (HROriginalWireBase.EquationIdeal K))
  have surj : Function.Surjective q.hom := by
    change Function.Surjective (Ideal.Quotient.mk (HROriginalWireBase.EquationIdeal K))
    exact Ideal.Quotient.mk_surjective
  change Mono (Spec.map q)
  exact nativeSpec_surjection_mono q surj

#print axioms nativeD5OriginalWireSurfaceToPolynomial_mono
end HigherReconstruction.D5ActualAffine
end
