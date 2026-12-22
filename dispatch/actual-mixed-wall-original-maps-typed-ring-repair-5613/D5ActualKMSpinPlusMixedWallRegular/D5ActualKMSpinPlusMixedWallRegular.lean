import D5ActualKMSpinPlusMixedWallV2Principal
import D5ActualKMSpinPlusWallV2PlaneAxisKernel
import D5ActualLocalizationRegularScalar
import D5ActualWallPrincipalKernelConjugate

/-! Regularity in the mixed wall is inherited from the actual V₂
generator through its genuine original principal overlap. It is not
assumed independently in a quotient ring. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open UniversalResidual HigherReconstruction.D5ActualAffine
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem actualKMSpinPlusMixedWall_qAxis_regular :
    IsLeftRegular
      (actualKMSpinPlusMixedWallRead K (actualKMSpinPlusWallMixedV2OriginalRing K (qAt K 2))-1) := by
  let A := ActualKMSpinPlusWallVPlane K
  let D := actualKMSpinPlusMixedWallV2Denom K
  let L := Localization.Away D
  let e : L ≃+* ActualKMSpinPlusMixedWallAmbient K := actualKMSpinPlusMixedWallV2PrincipalEquiv K
  let q : A := (MvPolynomial.X true : A) - (1 : A)
  have hV : IsLeftRegular q := actualKMSpinPlusWallV2PlaneAxis_regular K
  have hL : IsLeftRegular (algebraMap A L q) :=
    actualLocalization_mul_injective_of_mul_injective (Submonoid.powers D) q hV
  have hRead : e (algebraMap A L q) =
      actualKMSpinPlusMixedWallRead K (actualKMSpinPlusWallMixedV2OriginalRing K (qAt K 2))-1 :=
    (actualKMSpinPlusMixedWallV2PrincipalEquiv_reads K q).trans
      (actualKMSpinPlusMixedWallFromV2_reads_generator K)
  rw [← hRead]
  exact actualWallPrincipalRegular_conjugate e.symm _ (by
    simpa only [RingEquiv.symm_apply_apply] using hL)

#print axioms actualKMSpinPlusMixedWall_qAxis_regular
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
