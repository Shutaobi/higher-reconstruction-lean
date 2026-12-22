import D5GeoKMUniversalFirstFullWireFlipRaw
import Mathlib.Tactic.Ring

/-! Literal mixed U/V overlap of the chosen first original ratio:
the normalized V-side Y′=Ẑ+U² becomes U²(1+V² Ẑ)=U²H.
This uses the true reciprocal coordinate and not an alternate
dense-overlap identification. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
universe u v
variable (K : Type u) [Field K]
variable {R : Type v} [CommRing R]
variable (f : FirstUProduct K →+* R) (i : R)

def firstVOriginalYPrimeRaw : FirstUProduct K :=
  MvPolynomial.C (oldUZ K + oldUV K ^ 2)

theorem firstUVMixed_yPrime_read :
    firstFullWireFlipRaw K f i (firstVOriginalYPrimeRaw K) =
      f (MvPolynomial.C (oldUZ K)) + i ^ 2 := by
  have h : firstVOriginalYPrimeRaw K =
      MvPolynomial.C (oldUZ K) + firstFullWireRatio K ^ 2 := by
    simp only [firstVOriginalYPrimeRaw, firstFullWireRatio, map_add, map_pow]
  rw [h, map_add, map_pow, firstFullWireFlipRaw_Z, firstFullWireFlipRaw_ratio]

theorem firstUVMixed_yPrime_factor (h : f (firstFullWireRatio K) * i = 1) :
    firstFullWireFlipRaw K f i (firstVOriginalYPrimeRaw K) =
      i ^ 2 * f (MvPolynomial.C (oldUH K)) := by
  have coeff : f (MvPolynomial.C (oldUH K)) =
      1 + f (firstFullWireRatio K) ^ 2 * f (MvPolynomial.C (oldUZ K)) := by
    simp only [oldUH, firstFullWireRatio, map_add, map_mul, map_pow, map_one]
  rw [firstUVMixed_yPrime_read, coeff]
  calc
    _ = i ^ 2 + (f (firstFullWireRatio K) * i) ^ 2 * f (MvPolynomial.C (oldUZ K)) := by rw [h]; ring
    _ = _ := by ring

theorem firstUVMixed_yPrime_inverse_read (j : R)
    (hi : f (firstFullWireRatio K) * i = 1) (hj : f (MvPolynomial.C (oldUH K)) * j = 1) :
    firstFullWireFlipRaw K f i (firstVOriginalYPrimeRaw K) *
        (f (firstFullWireRatio K) ^ 2 * j) = 1 := by
  rw [firstUVMixed_yPrime_factor K f i hi]
  calc
    _ = (f (firstFullWireRatio K) * i) ^ 2 * (f (MvPolynomial.C (oldUH K)) * j) := by ring
    _ = 1 := by rw [hi, hj, one_pow, mul_one]

#print axioms firstUVMixed_yPrime_read
#print axioms firstUVMixed_yPrime_factor
#print axioms firstUVMixed_yPrime_inverse_read
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
