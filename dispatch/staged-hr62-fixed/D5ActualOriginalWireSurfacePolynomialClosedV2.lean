import HROriginalKMOriginalRawGraphOverPolynomial
import HROriginalKMNativeQuotientClosed

/-! The actual equation quotient of the original Wire into the
polynomial base gives the literal closed-immersion witnesses on
the target leg of the old properness factorization. This is
stronger than the existing categorical mono used for cancellation. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMOriginalRawAmbientOverPolynomial
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMNativeQuotientClosed
universe u
variable (K : Type u) [Field K]

private def wireEquationQuotientArrow : CommRingCat.of (HROriginalWireBase.Raw K) ⟶
    CommRingCat.of (HROriginalWireBase.Surface K) :=
  CommRingCat.ofHom (Ideal.Quotient.mk (HROriginalWireBase.EquationIdeal K))

private theorem wireEquationQuotientArrow_surjective :
    Function.Surjective (wireEquationQuotientArrow K).hom := by
  change Function.Surjective (Ideal.Quotient.mk (HROriginalWireBase.EquationIdeal K))
  exact Ideal.Quotient.mk_surjective

theorem nativeD5OriginalWireSurfaceToPolynomial_closed :
    Topology.IsClosedEmbedding (originalWireSurfaceToPolynomial K).base :=
  nativeSpec_surjection_closed _ _ (wireEquationQuotientArrow K)
    (wireEquationQuotientArrow_surjective K)

theorem nativeD5OriginalWireSurfaceToPolynomial_stalk_surj
    (x : Spec (CommRingCat.of (HROriginalWireBase.Surface K))) :
    Function.Surjective ((originalWireSurfaceToPolynomial K).stalkMap x).hom :=
  nativeSpec_surjection_stalk _ _ (wireEquationQuotientArrow K)
    (wireEquationQuotientArrow_surjective K) x

#print axioms nativeD5OriginalWireSurfaceToPolynomial_closed
#print axioms nativeD5OriginalWireSurfaceToPolynomial_stalk_surj
end HigherReconstruction.D5ActualAffine
end
