import D5GeoKMOriginalFirstWireReciprocalActualCoefficients
import D5GeoKMOriginalFirstWireReciprocalProductKernel

/-! Compare the independent U/V readings with the original raw
reciprocal evaluations through the literal smaller first-wire
projections. The projections are surjective after inverting exactly
the image of the first ratio, not by a flatness argument. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

universe u

private theorem reciprocalLocalizedQuotient_surjective {R S : Type u} [CommRing R] [CommRing S]
    (m : R →+* S) (p : R) (hm : Function.Surjective m)
    (q : Localization.Away p →+* Localization.Away (m p))
    (h : ∀ a, q (algebraMap R (Localization.Away p) a) = algebraMap S (Localization.Away (m p)) (m a)) :
    Function.Surjective q := by
  intro b
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (S := Localization.Away (m p)) (m p) b
  obtain ⟨z, hz⟩ := hm a
  let v := IsLocalization.Away.invSelf (S := Localization.Away p) p
  let s := algebraMap S (Localization.Away (m p)) (m p)
  have hs : IsUnit s := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (m p)) (m p)
  have hInv : s * q v = 1 := by
    have hq := congrArg q (IsLocalization.Away.mul_invSelf (S := Localization.Away p) p)
    rw [map_mul, map_one, h] at hq
    exact hq
  refine ⟨algebraMap R (Localization.Away p) z * v ^ n, ?_⟩
  apply (hs.pow n).mul_right_cancel
  rw [map_mul, map_pow, h]
  calc
    _ = algebraMap S (Localization.Away (m p)) (m z) * (s * q v) ^ n := by
      rw [mul_pow]
      ac_rfl
    _ = _ := by
      rw [hInv, one_pow, mul_one, hz]
      exact ha.symm

variable (K : Type u) [Field K]

theorem originalFirstWireUReciprocalActualCoefficient_factor :
    (originalFirstWireUReciprocalActualCoefficient K).comp (originalRawFirstToWireU K) =
      originalRawUFirstReciprocalRead K := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (firstFullWireRatio K))
  apply RingHom.ext
  intro a
  change originalFirstWireUReciprocalActualCoefficient K (originalRawFirstToWireU K (firstRawProjectiveRead K a)) =
    originalRawUFirstReciprocalRead K (firstRawProjectiveRead K a)
  rw [originalRawFirstToWireU_raw, originalFirstWireUReciprocalActualCoefficient_raw,
    originalRawUFirstReciprocalRead_base]

theorem originalFirstWireVReciprocalActualCoefficient_factor :
    (originalFirstWireVReciprocalActualCoefficient K).comp (originalRawFirstToWireV K) =
      originalRawVFirstReciprocalRead K := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (firstFullWireRatio K))
  apply RingHom.ext
  intro a
  change originalFirstWireVReciprocalActualCoefficient K (originalRawFirstToWireV K (firstRawProjectiveRead K a)) =
    originalRawVFirstReciprocalRead K (firstRawProjectiveRead K a)
  rw [originalRawFirstToWireV_raw, originalFirstWireVReciprocalActualCoefficient_raw,
    originalRawVFirstReciprocalRead_base]

theorem originalRawFirstWireReciprocalProductToU_surjective :
    Function.Surjective (originalRawFirstWireReciprocalProductToU K) :=
  MvPolynomial.map_surjective (originalRawFirstToWireU K)
    (reciprocalLocalizedQuotient_surjective (firstUProductCutRead K) (firstFullWireRatio K)
      (show Function.Surjective (firstUProductCutRead K) from Ideal.Quotient.mk_surjective)
      (originalRawFirstToWireU K) (originalRawFirstToWireU_raw K))

theorem originalRawFirstWireReciprocalProductToV_surjective :
    Function.Surjective (originalRawFirstWireReciprocalProductToV K) :=
  MvPolynomial.map_surjective (originalRawFirstToWireV K)
    (reciprocalLocalizedQuotient_surjective (firstVProductCutRead K) (firstFullWireRatio K)
      (show Function.Surjective (firstVProductCutRead K) from Ideal.Quotient.mk_surjective)
      (originalRawFirstToWireV K) (originalRawFirstToWireV_raw K))

#print axioms originalFirstWireUReciprocalActualCoefficient_factor
#print axioms originalFirstWireVReciprocalActualCoefficient_factor
#print axioms originalRawFirstWireReciprocalProductToU_surjective
#print axioms originalRawFirstWireReciprocalProductToV_surjective

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
