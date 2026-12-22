import HROriginalKMClosedFirstRatioComponentMixedAtoms

/-! The mixed pair's second projection agrees with the q₂=1
branch on every polynomial, hence on the actual whole ring. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedSixthMixedLaurent
open GenericDoubleRoot Weyl Singular
open HROriginalKMOriginalFieldFibrePairs HROriginalKMClosedVSpecialization
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem closedFirstRatioMixedRead_all :
    closedFirstRatioMixedRead K c i hi = (closedVReferenceNegative K).comp (closedVAxisRead K true 1) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change closedFirstRatioMixedRead K c i hi (MvPolynomial.C a) =
      closedVReferenceNegative K (closedVAxisRead K true 1 (MvPolynomial.C a))
    rw [closedFirstRatioMixedRead_C, closedVAxisRead_C, closedVReferenceNegative_C]
  · intro b
    cases b
    · change closedFirstRatioMixedRead K c i hi (closedVp K) =
        closedVReferenceNegative K (closedVAxisRead K true 1 (MvPolynomial.X (!true)))
      rw [closedFirstRatioMixedRead_p, closedVAxisRead_other, closedVReferenceNegative_X]
    · change closedFirstRatioMixedRead K c i hi (closedVq K) =
        closedVReferenceNegative K (closedVAxisRead K true 1 (MvPolynomial.X true))
      rw [closedFirstRatioMixedRead_q, closedVAxisRead_selected, map_one, map_one]

theorem closedFirstRatioMixedRead_snd (a : ClosedVField K c i hi 2) :
    closedSixthMixedFieldEquiv K c i hi 2
      (originalSixFieldPairSnd K c i hi (residue c) none (some 2) a) =
    closedVReferenceNegative K (closedVActualTranslatedTwo K c i hi a) := by
  obtain ⟨P,rfl⟩ := closedVActualPolynomialRead_surjective K c i hi 2 a
  have h : closedVActualTranslatedTwo K c i hi (closedVActualPolynomialRead K c i hi 2 P) =
      closedVAxisRead K true 1 P := closedVActualBranchRead_poly K c i hi 2 _ _ P
  rw [h]
  exact DFunLike.congr_fun (closedFirstRatioMixedRead_all K c i hi) P

#print axioms closedFirstRatioMixedRead_all
#print axioms closedFirstRatioMixedRead_snd
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedSixthMixedLaurent
