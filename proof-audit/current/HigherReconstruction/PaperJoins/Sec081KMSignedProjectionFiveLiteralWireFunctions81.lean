import D5ActualOriginalKMFullAffineMomentBaseAlgEquiv
import HROriginalKMOriginalCartanBase
import D5ActualContractionGammaHomCompSpecMap

/-! The five independent KM coordinate functions on the *actual wire
scheme* and its canonical inverse-signed Cartan presentation. The first and
four residual projective graph factors do not change these functions.
No arbitrary Cartan automorphism and no target marked End occurs. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.KMActualCartan81
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMOriginalCartanBase HROriginalWireBase
universe u
variable (K : Type u) [Field K] [CharZero K]

omit [CharZero K] in
theorem originalSurface_b_reads (j : Fin 5) :
    originalBToSurface K (MvPolynomial.X j) =
      Ideal.Quotient.mk (EquationIdeal K) (MvPolynomial.C (root K j)) := by
  change Ideal.Quotient.mk (EquationIdeal K)
    (MvPolynomial.C (MvPolynomial.rename (some : Fin 5 → Option (Fin 5)) (MvPolynomial.X j))) = _
  rw [MvPolynomial.rename_X]
  rfl

omit [CharZero K] in
theorem originalSurface_ground_reads (a : K) :
    originalBToSurface K (MvPolynomial.C a) =
      Ideal.Quotient.mk (EquationIdeal K) (MvPolynomial.C (MvPolynomial.C a)) := by
  change Ideal.Quotient.mk (EquationIdeal K)
    (MvPolynomial.C (MvPolynomial.rename (some : Fin 5 → Option (Fin 5)) (MvPolynomial.C a))) = _
  rw [MvPolynomial.rename_C]

variable {X : Scheme.{u}} (π : X ⟶ Spec (CommRingCat.of (Surface K)))

/-- The source projection normalized by the same literal five b coordinates.
Any model of the KM printed graph has the identical base map defined
this way, regardless of its affine atlas or its chosen tilting bundle. -/
def actualSignedSourceProjection : X ⟶ Spec (CommRingCat.of (ActualCBHAffineTraceBase K)) :=
  π ≫ Spec.map (CommRingCat.ofHom ((originalBToSurface K).comp
    (originalKMFullAffineMomentBaseAlgEquiv K).toRingEquiv.toRingHom))

theorem actualSignedSourceProjection_b (j : Fin 5) :
    nativeActualContractionGammaHom (actualSignedSourceProjection K π)
      ((originalKMFullAffineMomentBaseAlgEquiv K).symm (MvPolynomial.X j)) =
    nativeActualContractionGammaHom π (Ideal.Quotient.mk (EquationIdeal K)
      (MvPolynomial.C (root K j))) := by
  rw [actualSignedSourceProjection, nativeActualContractionGammaHom_compSpecMap]
  change nativeActualContractionGammaHom π
    (originalBToSurface K ((originalKMFullAffineMomentBaseAlgEquiv K)
      ((originalKMFullAffineMomentBaseAlgEquiv K).symm (MvPolynomial.X j)))) = _
  rw [AlgEquiv.apply_symm_apply, originalSurface_b_reads]

theorem actualSignedSourceProjection_ground (a : K) :
    nativeActualContractionGammaHom (actualSignedSourceProjection K π)
      ((originalKMFullAffineMomentBaseAlgEquiv K).symm (MvPolynomial.C a)) =
    nativeActualContractionGammaHom π (Ideal.Quotient.mk (EquationIdeal K)
      (MvPolynomial.C (MvPolynomial.C a))) := by
  rw [actualSignedSourceProjection, nativeActualContractionGammaHom_compSpecMap]
  change nativeActualContractionGammaHom π
    (originalBToSurface K ((originalKMFullAffineMomentBaseAlgEquiv K)
      ((originalKMFullAffineMomentBaseAlgEquiv K).symm (MvPolynomial.C a)))) = _
  rw [AlgEquiv.apply_symm_apply, originalSurface_ground_reads]

#print axioms originalSurface_b_reads
#print axioms originalSurface_ground_reads
#print axioms actualSignedSourceProjection_b
#print axioms actualSignedSourceProjection_ground
end HigherReconstruction.D5ActualAffine.KMActualCartan81
end
