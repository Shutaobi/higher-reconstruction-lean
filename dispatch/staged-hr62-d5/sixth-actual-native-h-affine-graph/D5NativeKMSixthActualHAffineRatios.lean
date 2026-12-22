import D5NativeKMSixthActualUnimodularPairs

/-! A literal affine dehomogenization of the original four K–M pairs on
D(P_u H). In the first three projective factors we read u_j/v_j; in the
last we read v₄/u₄. This does not invert V or claim a global scheme atlas. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.Spectra

open AlgebraicGeometry CategoryTheory
open scoped BigOperators
universe u
variable {K : Type u} [Field K]

abbrev NativeSixthHPrincipalRing (c : K) (i : {z : K // z ^ 2 = -1}) :=
  Localization.Away (nativeUChartProduct c i * nativeUChartH c i)

def nativeSixthHPrincipalRead (c : K) (i : {z : K // z ^ 2 = -1}) :
    nativeUChartRing c i →+* NativeSixthHPrincipalRing c i := algebraMap _ _

private theorem nativeSixthH_product_isUnit (c : K) (i : {z : K // z ^ 2 = -1}) :
    IsUnit (nativeSixthHPrincipalRead c i (nativeUChartProduct c i)) :=
  IsLocalization.Away.isUnit_of_dvd (S := NativeSixthHPrincipalRing c i)
    (nativeUChartProduct c i * nativeUChartH c i) ⟨nativeUChartH c i, rfl⟩

private theorem nativeSixthH_H_isUnit (c : K) (i : {z : K // z ^ 2 = -1}) :
    IsUnit (nativeSixthHPrincipalRead c i (nativeUChartH c i)) :=
  IsLocalization.Away.isUnit_of_dvd (S := NativeSixthHPrincipalRing c i)
    (nativeUChartProduct c i * nativeUChartH c i)
    ⟨nativeUChartProduct c i, mul_comm _ _⟩

def nativeSixthHPrincipalFromPu (c : K) (i : {z : K // z ^ 2 = -1}) :
    NativeSixthPrincipalRing c i →+* NativeSixthHPrincipalRing c i :=
  IsLocalization.Away.lift (S := NativeSixthPrincipalRing c i) (g := nativeSixthHPrincipalRead c i)
    (nativeUChartProduct c i) (nativeSixthH_product_isUnit c i)

theorem nativeSixthHPrincipalFromPu_read (c : K) (i : {z : K // z ^ 2 = -1})
    (a : nativeUChartRing c i) :
    nativeSixthHPrincipalFromPu c i (nativeSixthPrincipalRead c i a) =
      nativeSixthHPrincipalRead c i a :=
  IsLocalization.Away.lift_eq (S := NativeSixthPrincipalRing c i) (g := nativeSixthHPrincipalRead c i)
    (nativeUChartProduct c i) (nativeSixthH_product_isUnit c i) a

def nativeSixthHNumerator (c : K) (i : {z : K // z ^ 2 = -1}) (j : Fin 4) :
    nativeUChartRing c i :=
  if j.val = 3 then nativeSixthPairV c i j else nativeSixthPairU c i j

def nativeSixthHDenominator (c : K) (i : {z : K // z ^ 2 = -1}) (j : Fin 4) :
    nativeUChartRing c i :=
  if j.val = 3 then nativeSixthPairU c i j else nativeSixthPairV c i j

theorem nativeSixthHDenominator_isUnit (c : K) (i : {z : K // z ^ 2 = -1}) (j : Fin 4) :
    IsUnit (nativeSixthHPrincipalRead c i (nativeSixthHDenominator c i j)) := by
  by_cases hj : j.val = 3
  · rw [nativeSixthHDenominator, if_pos hj, nativeSixthPairU, if_pos hj]
    exact nativeSixthH_H_isUnit c i
  · rw [nativeSixthHDenominator, if_neg hj, nativeSixthPairV, if_neg hj,
      ← nativeSixthHPrincipalFromPu_read]
    exact IsUnit.map (nativeSixthHPrincipalFromPu c i) (nativeSixth_tail_isUnit c i j)

def nativeSixthHAffineRatio (c : K) (i : {z : K // z ^ 2 = -1}) (j : Fin 4) :
    NativeSixthHPrincipalRing c i :=
  nativeSixthHPrincipalRead c i (nativeSixthHNumerator c i j) *
    ↑((nativeSixthHDenominator_isUnit c i j).unit⁻¹)

theorem nativeSixthHAffineRatio_mul_denominator (c : K) (i : {z : K // z ^ 2 = -1}) (j : Fin 4) :
    nativeSixthHAffineRatio c i j * nativeSixthHPrincipalRead c i (nativeSixthHDenominator c i j) =
      nativeSixthHPrincipalRead c i (nativeSixthHNumerator c i j) := by
  let v := (nativeSixthHDenominator_isUnit c i j).unit
  have hv : (v : NativeSixthHPrincipalRing c i) =
      nativeSixthHPrincipalRead c i (nativeSixthHDenominator c i j) :=
    (nativeSixthHDenominator_isUnit c i j).unit_spec
  change (nativeSixthHPrincipalRead c i (nativeSixthHNumerator c i j) * ↑v⁻¹) *
    nativeSixthHPrincipalRead c i (nativeSixthHDenominator c i j) = _
  rw [← hv, mul_assoc, Units.inv_mul, mul_one]

#print axioms nativeSixthHPrincipalFromPu_read
#print axioms nativeSixthHDenominator_isUnit
#print axioms nativeSixthHAffineRatio_mul_denominator

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.Spectra
