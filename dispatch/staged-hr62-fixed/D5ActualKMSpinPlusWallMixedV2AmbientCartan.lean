import D5ActualKMSpinPlusWallMixedV2PivotRead

/-! The original mixed V₂ arrow preserves the full Cartan polynomial
in the ambient overlap, before imposing the line ideal or the wall. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal UniversalResidual HROriginalSecondPivotCommon
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem actualKMSpinPlusWallMixedV2OriginalRing_coeff (a : W4Universal.Cartan K) :
    actualKMSpinPlusWallMixedV2OriginalRing K (eAtCoeff K 2 a) = exactOldVDenseUCartan K a := by
  let e := exactReciprocalSixthCommonEquiv K
  have h0 : e.symm (actualKMSpinPlusWallMixedV2OriginalRing K (eAtCoeff K 2 a)) =
      universalOldVCartanToSixth K a := sixthPivotToSixthCommonEquiv_marked K 2 a
  have h1 : e.symm (exactOldVDenseUCartan K a) = universalOldVCartanToSixth K a :=
    exactReciprocalSixthCommonEquiv_inv_cartan K a
  exact e.symm.injective (h0.trans h1.symm)

#print axioms actualKMSpinPlusWallMixedV2OriginalRing_coeff
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
