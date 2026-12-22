import D5GeoActualCBHTraceCoefficientTransport

/-! Transport the literal signed Cartan equation and its F,G,P over
the already checked marked parameter equivalence. The quotient of
this equation is not here asserted to be a CBH corner. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMOriginalCartanBase
open HigherReconstruction.D5Contact.Formal.Geometry.Weyl

universe u
variable (K : Type u) [Field K] [CharZero K]

def originalCBHTraceToKMRead : ActualCBHAffineTraceBase K →+* OriginalParameters K :=
  (originalKMFullAffineMomentBaseAlgEquiv K).toRingEquiv.toRingHom

theorem originalCBHTraceCoordinates_toKM (j : Fin 5) :
    originalCBHTraceToKMRead K (actualD5DeformationCoordinates (originalCBHTraceCartanRead K) j) =
      actualD5DeformationCoordinates (actualCartanUniversalRoot K) j := by
  change originalKMFullAffineMomentBaseAlgEquiv K
    (actualD5DeformationCoordinates (originalCBHTraceCartanRead K) j) = _
  rw [← originalCBHTraceCoefficientRead_X, originalCBHTraceCoefficientRead_toKM,
    actualD5DeformationBaseRead, MvPolynomial.eval₂Hom_X']

theorem originalCBHTraceFamilyF_toKM :
    (familyF (originalCBHTraceCartanRead K)).map (originalCBHTraceToKMRead K) =
      familyF (actualCartanUniversalRoot K) := by
  rw [actualD5_familyF_deformationCoordinates (originalCBHTraceCartanRead K),
    actualD5_familyF_deformationCoordinates (actualCartanUniversalRoot K)]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C, Polynomial.map_neg, map_neg, map_pow, originalCBHTraceCoordinates_toKM]

theorem originalCBHTraceFamilyG_toKM :
    (familyG (originalCBHTraceCartanRead K)).map (originalCBHTraceToKMRead K) =
      familyG (actualCartanUniversalRoot K) := by
  rw [actualD5_familyG_deformationCoordinates (originalCBHTraceCartanRead K),
    actualD5_familyG_deformationCoordinates (actualCartanUniversalRoot K)]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C, Polynomial.map_neg, map_neg, originalCBHTraceCoordinates_toKM]

theorem originalCBHTraceOrbitProduct_toKM :
    originalCBHTraceToKMRead K (orbitProduct (originalCBHTraceCartanRead K)) =
      orbitProduct (actualCartanUniversalRoot K) :=
  originalCBHTraceCoordinates_toKM K 4

def originalCBHTraceLiteralEquation : MvPolynomial (Fin 3) (ActualCBHAffineTraceBase K) :=
  actualD5DeformationPolynomial (actualD5DeformationCoordinates (originalCBHTraceCartanRead K))

theorem originalCBHTraceLiteralEquation_read :
    MvPolynomial.map (originalCBHTraceCoefficientRead K)
      (actualD5DeformationPolynomial (MvPolynomial.X : Fin 5 → D5DeformationCoefficientRing K)) =
        originalCBHTraceLiteralEquation K := by
  rw [actualD5DeformationPolynomial_map, originalCBHTraceLiteralEquation]
  exact congrArg actualD5DeformationPolynomial (funext (originalCBHTraceCoefficientRead_X K))

theorem originalCBHTraceLiteralEquation_toKM :
    MvPolynomial.map (originalCBHTraceToKMRead K) (originalCBHTraceLiteralEquation K) =
      actualCartanUniversalEquation K := by
  rw [originalCBHTraceLiteralEquation, actualD5DeformationPolynomial_map]
  have h : originalCBHTraceToKMRead K ∘ actualD5DeformationCoordinates (originalCBHTraceCartanRead K) =
      actualD5DeformationCoordinates (actualCartanUniversalRoot K) :=
    funext (originalCBHTraceCoordinates_toKM K)
  rw [h]
  exact actualD5DeformationPolynomial_specializes (actualCartanUniversalRoot K)

#print axioms originalCBHTraceCoordinates_toKM
#print axioms originalCBHTraceFamilyF_toKM
#print axioms originalCBHTraceFamilyG_toKM
#print axioms originalCBHTraceOrbitProduct_toKM
#print axioms originalCBHTraceLiteralEquation_read
#print axioms originalCBHTraceLiteralEquation_toKM
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
