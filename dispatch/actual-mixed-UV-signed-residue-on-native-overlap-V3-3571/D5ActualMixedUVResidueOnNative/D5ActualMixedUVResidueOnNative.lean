import D5ActualMixedUVRelativeResidue
import D5GeoKMUniversalSixthActualVInjection
import D5ActualFirstUSixthResidueDenominator

/-! The mixed U/V residue identities on the actual old-U sixth chart
further restricted at the original V. Here both inverses are constructed
from genuine localization/old-U chart unit receipts. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
universe u
variable (K : Type u) [Field K] [CharZero K]

def originalSixthMixedRaw : FirstUProduct K →+* OldUPrincipalV K :=
  (oldUPrincipalVRead K).comp ((oldUPrincipalRead K).comp (firstURawToChart K))

omit [CharZero K] in
theorem originalSixthMixedRaw_C (w : OldUBase K) :
    originalSixthMixedRaw K (MvPolynomial.C w) = oldUPrincipalVRead K (oldUBaseToPu K w) :=
  congrArg ((oldUPrincipalVRead K).comp (oldUPrincipalRead K)) (firstURawToChart_C K w)

def originalSixthMixedRatioInv : OldUPrincipalV K :=
  IsLocalization.Away.invSelf (S := OldUPrincipalV K) (oldUBaseToPu K (oldUV K))

omit [CharZero K] in
theorem originalSixthMixedRatio_mul_inv :
    originalSixthMixedRaw K (firstFullWireRatio K) * originalSixthMixedRatioInv K = 1 := by
  rw [firstFullWireRatio, originalSixthMixedRaw_C]
  exact IsLocalization.Away.mul_invSelf (S := OldUPrincipalV K) (oldUBaseToPu K (oldUV K))

theorem originalSixthMixedH_unit :
    IsUnit (originalSixthMixedRaw K (MvPolynomial.C (oldUH K))) := by
  rw [originalSixthMixedRaw_C]
  exact (actual_oldU_H_unit_on_universal_Pu K).map (oldUPrincipalVRead K)

def originalSixthMixedHInv : OldUPrincipalV K :=
  ↑((originalSixthMixedH_unit K).unit⁻¹)

theorem originalSixthMixedH_mul_inv :
    originalSixthMixedRaw K (MvPolynomial.C (oldUH K)) * originalSixthMixedHInv K = 1 := by
  let u : (OldUPrincipalV K)ˣ := (originalSixthMixedH_unit K).unit
  have hu : (↑u : OldUPrincipalV K) = originalSixthMixedRaw K (MvPolynomial.C (oldUH K)) :=
    (originalSixthMixedH_unit K).unit_spec
  change originalSixthMixedRaw K (MvPolynomial.C (oldUH K)) * (↑(u⁻¹) : OldUPrincipalV K) = 1
  exact (congrArg (fun a : OldUPrincipalV K => a * (↑(u⁻¹) : OldUPrincipalV K)) hu.symm).trans
    (Units.mul_inv u)

def originalSixthMixedYPrimeInv : OldUPrincipalV K :=
  originalSixthMixedRaw K (firstFullWireRatio K) ^ 2 * originalSixthMixedHInv K

theorem originalSixthMixedYPrime_mul_inv :
    firstFullWireFlipRaw K (originalSixthMixedRaw K) (originalSixthMixedRatioInv K)
        (firstVOriginalYPrimeRaw K) * originalSixthMixedYPrimeInv K = 1 :=
  firstUVMixed_yPrime_inverse_read K (originalSixthMixedRaw K) (originalSixthMixedRatioInv K)
    (originalSixthMixedHInv K) (originalSixthMixedRatio_mul_inv K) (originalSixthMixedH_mul_inv K)

theorem originalSixthMixedResidue_same :
    -(firstUVMixedYPrimeUDet K (originalSixthMixedRaw K) (originalSixthMixedRatioInv K)) *
        originalSixthMixedYPrimeInv K = -originalSixthMixedHInv K :=
  firstUVMixedResidueCoefficients K (originalSixthMixedRaw K) (originalSixthMixedRatioInv K)
    (originalSixthMixedHInv K) (originalSixthMixedRatio_mul_inv K)

#print axioms originalSixthMixedRaw_C
#print axioms originalSixthMixedRatio_mul_inv
#print axioms originalSixthMixedH_mul_inv
#print axioms originalSixthMixedYPrime_mul_inv
#print axioms originalSixthMixedResidue_same
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
