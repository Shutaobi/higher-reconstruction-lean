import HROriginalKMIndependentOldRawIso
import HROriginalKMIndependentOldRawWireOverPolynomial
import HROriginalKMOriginalRawGraphOverPolynomial
import HROriginalKMSpecSurjectionMono

/-! The actual comparison between the independent old model and the
native six-chart model fixes the actual contraction to the original
wire hypersurface. Cancel the exact original quotient immersion
after checking the shared polynomial base. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMIndependentOldRawAtlas
open HROriginalKMOriginalRawAmbientOverPolynomial HROriginalKMOriginalRawGraphIntoAmbient
open HROriginalKMNamedSixFaithfulTarget HROriginalKMSpecSurjectionMono
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem nativeToIndependentOldRawIso_over_wire :
    (nativeToIndependentOldRawIso K).hom ≫ independentOldRawWireProjection K = originalSixWireProjection K := by
  letI : Mono (originalWireSurfaceToPolynomial K) :=
    nativeSpec_surjection_mono
      (CommRingCat.ofHom (Ideal.Quotient.mk (HROriginalWireBase.EquationIdeal K)))
      Ideal.Quotient.mk_surjective
  apply (cancel_mono (originalWireSurfaceToPolynomial K)).mp
  rw [Category.assoc, independentOldRawWireProjection_over_polynomial, ← Category.assoc,
    nativeToIndependentOldRawIso_ambient, originalRawGraph_over_polynomial]

#print axioms nativeToIndependentOldRawIso_over_wire
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMIndependentOldRawAtlas
