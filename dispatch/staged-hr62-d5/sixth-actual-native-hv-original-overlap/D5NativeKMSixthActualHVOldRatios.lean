import D5NativeKMSixthActualHAffineRatios

/-! The original K–M sixth H-chart and the original v-chart give the same
four affine projective readings on the actual common D(P_u H V).
The proof uses the named reciprocal chart isomorphism, not an abstract
coordinate substitution or density assertion. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.Spectra

open AlgebraicGeometry CategoryTheory
open scoped BigOperators
universe u
variable {K : Type u} [Field K]

abbrev NativeSixthHVPrincipalRing (c : K) (i : {z : K // z ^ 2 = -1}) :=
  Localization.Away ((nativeUChartProduct c i * nativeUChartH c i) * nativeUChartRatio c i)

def nativeSixthHVPrincipalRead (c : K) (i : {z : K // z ^ 2 = -1}) :
    nativeUChartRing c i →+* NativeSixthHVPrincipalRing c i := algebraMap _ _

private theorem nativeSixthHV_Hprod_isUnit (c : K) (i : {z : K // z ^ 2 = -1}) :
    IsUnit (nativeSixthHVPrincipalRead c i (nativeUChartProduct c i * nativeUChartH c i)) :=
  IsLocalization.Away.isUnit_of_dvd (S := NativeSixthHVPrincipalRing c i)
    ((nativeUChartProduct c i * nativeUChartH c i) * nativeUChartRatio c i)
    ⟨nativeUChartRatio c i, rfl⟩

private theorem nativeSixthHV_V_isUnit (c : K) (i : {z : K // z ^ 2 = -1}) :
    IsUnit (nativeSixthHVPrincipalRead c i (nativeUChartRatio c i)) :=
  IsLocalization.Away.isUnit_of_dvd (S := NativeSixthHVPrincipalRing c i)
    ((nativeUChartProduct c i * nativeUChartH c i) * nativeUChartRatio c i)
    ⟨nativeUChartProduct c i * nativeUChartH c i, mul_comm _ _⟩

def nativeSixthHVFromH (c : K) (i : {z : K // z ^ 2 = -1}) :
    NativeSixthHPrincipalRing c i →+* NativeSixthHVPrincipalRing c i :=
  IsLocalization.Away.lift (S := NativeSixthHPrincipalRing c i) (g := nativeSixthHVPrincipalRead c i)
    (nativeUChartProduct c i * nativeUChartH c i) (nativeSixthHV_Hprod_isUnit c i)

theorem nativeSixthHVFromH_read (c : K) (i : {z : K // z ^ 2 = -1}) (a : nativeUChartRing c i) :
    nativeSixthHVFromH c i (nativeSixthHPrincipalRead c i a) =
      nativeSixthHVPrincipalRead c i a :=
  IsLocalization.Away.lift_eq (S := NativeSixthHPrincipalRing c i) (g := nativeSixthHVPrincipalRead c i)
    (nativeUChartProduct c i * nativeUChartH c i) (nativeSixthHV_Hprod_isUnit c i) a

def nativeSixthHVFromOverlap (c : K) (i : {z : K // z ^ 2 = -1}) :
    Overlap (actual c i).rev →+* NativeSixthHVPrincipalRing c i :=
  IsLocalization.Away.lift (S := Overlap (actual c i).rev) (g := nativeSixthHVPrincipalRead c i)
    (nativeUChartRatio c i) (nativeSixthHV_V_isUnit c i)

theorem nativeSixthHVFromOverlap_read
    (c : K) (i : {z : K // z ^ 2 = -1}) (a : nativeUChartRing c i) :
    nativeSixthHVFromOverlap c i (nativeSixthNewOverlapRead c i a) =
      nativeSixthHVPrincipalRead c i a :=
  IsLocalization.Away.lift_eq (S := Overlap (actual c i).rev) (g := nativeSixthHVPrincipalRead c i)
    (nativeUChartRatio c i) (nativeSixthHV_V_isUnit c i) a

def nativeSixthHVOldRead (c : K) (i : {z : K // z ^ 2 = -1}) :
    VChart c i →+* NativeSixthHVPrincipalRing c i :=
  (nativeSixthHVFromOverlap c i).comp (nativeSixthOldOverlapRead c i)

def nativeSixthHVOldNumerator (c : K) (i : {z : K // z ^ 2 = -1}) (j : Fin 4) : VChart c i :=
  if j.val = 3 then ∏ k ∈ nativeSixthTailIndices j, headFactor c i k else headYPrime c i

def nativeSixthHVOldDenominator (c : K) (i : {z : K // z ^ 2 = -1}) (j : Fin 4) : VChart c i :=
  if j.val = 3 then headYPrime c i else ∏ k ∈ nativeSixthTailIndices j, headFactor c i k

def nativeSixthHVScale (c : K) (i : {z : K // z ^ 2 = -1}) (j : Fin 4) :
    NativeSixthHVPrincipalRing c i :=
  nativeSixthHVFromOverlap c i (gen (actual c i).rev) ^ nativeSixthPairExponent j

private theorem nativeSixthHVScale_isUnit (c : K) (i : {z : K // z ^ 2 = -1}) (j : Fin 4) :
    IsUnit (nativeSixthHVScale c i j) := by
  have h : nativeSixthHVFromOverlap c i (gen (actual c i).rev) =
      nativeSixthHVPrincipalRead c i (nativeUChartRatio c i) :=
    nativeSixthHVFromOverlap_read c i (nativeUChartRatio c i)
  rw [nativeSixthHVScale, h]
  exact (nativeSixthHV_V_isUnit c i).pow _

private theorem nativeSixthHV_pairU_scale (c : K) (i : {z : K // z ^ 2 = -1}) (j : Fin 4) :
    nativeSixthHVPrincipalRead c i (nativeSixthPairU c i j) =
      nativeSixthHVOldRead c i (headYPrime c i) * nativeSixthHVScale c i j := by
  have h := congrArg (nativeSixthHVFromOverlap c i) (nativeSixthPairU_overlap c i j)
  simpa only [nativeSixthHVFromOverlap_read, nativeSixthHVOldRead, nativeSixthHVScale,
    RingHom.comp_apply, map_mul, map_pow] using h

private theorem nativeSixthHV_pairV_scale (c : K) (i : {z : K // z ^ 2 = -1}) (j : Fin 4) :
    nativeSixthHVPrincipalRead c i (nativeSixthPairV c i j) =
      nativeSixthHVOldRead c i (∏ k ∈ nativeSixthTailIndices j, headFactor c i k) *
        nativeSixthHVScale c i j := by
  have h := congrArg (nativeSixthHVFromOverlap c i) (nativeSixthPairV_overlap c i j)
  simpa only [nativeSixthHVFromOverlap_read, nativeSixthHVOldRead, nativeSixthHVScale,
    RingHom.comp_apply, map_mul, map_pow] using h

private theorem nativeSixthHVNumerator_scale (c : K) (i : {z : K // z ^ 2 = -1}) (j : Fin 4) :
    nativeSixthHVPrincipalRead c i (nativeSixthHNumerator c i j) =
      nativeSixthHVOldRead c i (nativeSixthHVOldNumerator c i j) * nativeSixthHVScale c i j := by
  by_cases hj : j.val = 3
  · simpa only [nativeSixthHNumerator, nativeSixthHVOldNumerator, if_pos hj]
      using nativeSixthHV_pairV_scale c i j
  · simpa only [nativeSixthHNumerator, nativeSixthHVOldNumerator, if_neg hj]
      using nativeSixthHV_pairU_scale c i j

private theorem nativeSixthHVDenominator_scale (c : K) (i : {z : K // z ^ 2 = -1}) (j : Fin 4) :
    nativeSixthHVPrincipalRead c i (nativeSixthHDenominator c i j) =
      nativeSixthHVOldRead c i (nativeSixthHVOldDenominator c i j) * nativeSixthHVScale c i j := by
  by_cases hj : j.val = 3
  · simpa only [nativeSixthHDenominator, nativeSixthHVOldDenominator, if_pos hj]
      using nativeSixthHV_pairU_scale c i j
  · simpa only [nativeSixthHDenominator, nativeSixthHVOldDenominator, if_neg hj]
      using nativeSixthHV_pairV_scale c i j

theorem nativeSixthHVAffineRatio_mul_oldDenominator
    (c : K) (i : {z : K // z ^ 2 = -1}) (j : Fin 4) :
    nativeSixthHVFromH c i (nativeSixthHAffineRatio c i j) *
        nativeSixthHVOldRead c i (nativeSixthHVOldDenominator c i j) =
      nativeSixthHVOldRead c i (nativeSixthHVOldNumerator c i j) := by
  have h := congrArg (nativeSixthHVFromH c i) (nativeSixthHAffineRatio_mul_denominator c i j)
  simp only [map_mul, nativeSixthHVFromH_read, nativeSixthHVDenominator_scale,
    nativeSixthHVNumerator_scale, ← mul_assoc] at h
  exact (nativeSixthHVScale_isUnit c i j).mul_right_cancel h

theorem nativeSixthHVOldDenominator_isUnit (c : K) (i : {z : K // z ^ 2 = -1}) (j : Fin 4) :
    IsUnit (nativeSixthHVOldRead c i (nativeSixthHVOldDenominator c i j)) := by
  have h := IsUnit.map (nativeSixthHVFromH c i) (nativeSixthHDenominator_isUnit c i j)
  rw [nativeSixthHVFromH_read, nativeSixthHVDenominator_scale] at h
  exact isUnit_of_mul_isUnit_left h

def nativeSixthHVOldAffineRatio (c : K) (i : {z : K // z ^ 2 = -1}) (j : Fin 4) :
    NativeSixthHVPrincipalRing c i :=
  nativeSixthHVOldRead c i (nativeSixthHVOldNumerator c i j) *
    ↑((nativeSixthHVOldDenominator_isUnit c i j).unit⁻¹)

theorem nativeSixthHVAffineRatio_matches_old (c : K) (i : {z : K // z ^ 2 = -1}) (j : Fin 4) :
    nativeSixthHVFromH c i (nativeSixthHAffineRatio c i j) = nativeSixthHVOldAffineRatio c i j := by
  have h := nativeSixthHVOldDenominator_isUnit c i j
  apply h.mul_right_cancel
  rw [nativeSixthHVAffineRatio_mul_oldDenominator, nativeSixthHVOldAffineRatio, mul_assoc,
    Units.inv_mul_of_eq h.unit_spec, mul_one]

#print axioms nativeSixthHVFromH_read
#print axioms nativeSixthHVFromOverlap_read
#print axioms nativeSixthHVAffineRatio_mul_oldDenominator
#print axioms nativeSixthHVOldDenominator_isUnit
#print axioms nativeSixthHVAffineRatio_matches_old

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.Spectra
