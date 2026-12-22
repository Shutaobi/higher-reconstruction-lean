import D5GeoKMUniversalFirstFullWireNormalizedOverlap

/-! The localization in the actual v-first full reciprocal ring at the
marked P_v agrees with the old normalized P_v element, literally.
This is the coefficient read needed to compare the two localization
orders over the same original v-chart, without a new normalization. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal
universe u
variable (K : Type u) [Field K]

theorem fullFirstVCutLocalizedEquiv_Pv :
    fullFirstVCutLocalizedEquiv K
        (fullFirstVRawRead K (MvPolynomial.C (firstVParamProduct K))) =
      algebraMap (OldVChart K) (FullFirstOldVReciprocal K) (oldVProduct K) := by
  have h :
      actualFirstVCutEquiv K (firstVProductCutRead K (MvPolynomial.C (firstVParamProduct K))) =
        oldVProduct K := by
    change firstVProductCutToChart K (firstVProductCutRead K (MvPolynomial.C (firstVParamProduct K))) =
      oldVProduct K
    rw [firstVProductCutToChart_read, firstVRawToOldV_C, firstVBase_read_product]
  exact (fullFirstVCutLocalizedEquiv_read K
      (firstVProductCutRead K (MvPolynomial.C (firstVParamProduct K)))).trans
    (congrArg (algebraMap (OldVChart K) (FullFirstOldVReciprocal K)) h)

#print axioms fullFirstVCutLocalizedEquiv_Pv

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
