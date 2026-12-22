import D5GeoKMUniversalResidualNativeSpecialization
import D5GeoKMAdjacent34ResidualOverlap

/-! The third and fourth literal Katz–Morrison pivot ideals, over the
same already fixed native VChart(c,i). First read the four ordered
Cartan products in the native chart. The three generators of each
ideal then agree in the identical polynomial ring, without any
localization or replacement of the named pivots. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual

open W4Universal W4NativeSpecialization
universe u
variable {K : Type u} [Field K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

theorem nativeThirdNamedPrefix :
    nativePrefixAt c i (2 : Fin 5) = headFactor c i 0 * headFactor c i 1 := by
  change w4CartanNative c i
    ((if (0 : Fin 5) < 2 then ell K 0 else 1) *
      (if (1 : Fin 5) < 2 then ell K 1 else 1) *
      (if (2 : Fin 5) < 2 then ell K 2 else 1) *
      (if (3 : Fin 5) < 2 then ell K 3 else 1) *
      (if (4 : Fin 5) < 2 then ell K 4 else 1)) = _
  simp (disch := decide) only [if_pos, if_neg, map_mul, map_one, w4CartanNative_ell, one_mul, mul_one]

theorem nativeThirdNamedSuffix :
    nativeSuffixAt c i (2 : Fin 5) = thirdTail c i := by
  rw [adjacent34_tail_exact, fourthTail]
  change w4CartanNative c i
    ((if (2 : Fin 5) < 0 then ell K 0 else 1) *
      (if (2 : Fin 5) < 1 then ell K 1 else 1) *
      (if (2 : Fin 5) < 2 then ell K 2 else 1) *
      (if (2 : Fin 5) < 3 then ell K 3 else 1) *
      (if (2 : Fin 5) < 4 then ell K 4 else 1)) = _
  simp (disch := decide) only [if_pos, if_neg, map_mul, map_one, w4CartanNative_ell, one_mul, mul_one]

theorem nativeFourthNamedPrefix :
    nativePrefixAt c i (3 : Fin 5) = (headFactor c i 0 * headFactor c i 1) * headFactor c i 2 := by
  change w4CartanNative c i
    ((if (0 : Fin 5) < 3 then ell K 0 else 1) *
      (if (1 : Fin 5) < 3 then ell K 1 else 1) *
      (if (2 : Fin 5) < 3 then ell K 2 else 1) *
      (if (3 : Fin 5) < 3 then ell K 3 else 1) *
      (if (4 : Fin 5) < 3 then ell K 4 else 1)) = _
  simp (disch := decide) only [if_pos, if_neg, map_mul, map_one, w4CartanNative_ell, one_mul, mul_one]

theorem nativeFourthNamedSuffix :
    nativeSuffixAt c i (3 : Fin 5) = fourthTail c i := by
  change w4CartanNative c i
    ((if (3 : Fin 5) < 0 then ell K 0 else 1) *
      (if (3 : Fin 5) < 1 then ell K 1 else 1) *
      (if (3 : Fin 5) < 2 then ell K 2 else 1) *
      (if (3 : Fin 5) < 3 then ell K 3 else 1) *
      (if (3 : Fin 5) < 4 then ell K 4 else 1)) = headFactor c i 4
  simp (disch := decide) only [if_pos, if_neg, map_mul, map_one, w4CartanNative_ell, one_mul, mul_one]

theorem nativeThirdNamedIdeal :
    nativePivotAtIdeal c i (2 : Fin 5) = thirdPivotIdeal c i := by
  simp only [nativePivotAtIdeal, thirdPivotIdeal, nativeThirdNamedPrefix, nativeThirdNamedSuffix, mul_assoc]

theorem nativeFourthNamedIdeal :
    nativePivotAtIdeal c i (3 : Fin 5) = fourthPivotIdeal c i := by
  simp only [nativePivotAtIdeal, fourthPivotIdeal, nativeFourthNamedPrefix, nativeFourthNamedSuffix, mul_assoc]

#print axioms nativeThirdNamedPrefix
#print axioms nativeThirdNamedSuffix
#print axioms nativeFourthNamedPrefix
#print axioms nativeFourthNamedSuffix
#print axioms nativeThirdNamedIdeal
#print axioms nativeFourthNamedIdeal

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual
