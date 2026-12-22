import D5GeoKMUniversalResidualNativeSpecialization

/-! Literal equality of native quotient ideals in the same three middle
polynomial rings A₂, A₃, A₄. The first and fifth pivot use a one-variable
presentation instead and require the explicit linear eliminations. -/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual
universe u
open W4Universal W4NativeSpecialization
variable {K : Type u} [Field K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

theorem nativePrefix_first : nativePrefixAt c i (0 : Fin 5) = 1 := by
  have h : prefixAt K (0 : Fin 5) = 1 := by
    change (1 : Cartan K) * 1 * 1 * 1 * 1 = 1
    simp only [mul_one]
  rw [nativePrefixAt, h, map_one]

theorem nativeSuffix_fifth : nativeSuffixAt c i (4 : Fin 5) = 1 := by
  have h : suffixAt K (4 : Fin 5) = 1 := by
    change (1 : Cartan K) * 1 * 1 * 1 * 1 = 1
    simp only [mul_one]
  rw [nativeSuffixAt, h, map_one]

private theorem nativeTail_succ_one : (0 : Fin 4).succ = (1 : Fin 5) := by decide
private theorem nativeTail_succ_two : (0 : Fin 3).succ.succ = (2 : Fin 5) := by decide
private theorem nativeTail_succ_three : (0 : Fin 2).succ.succ.succ = (3 : Fin 5) := by decide
private theorem nativeTail_succ_four : (1 : Fin 2).succ.succ.succ = (4 : Fin 5) := by decide

theorem nativeSuffix_first : nativeSuffixAt c i (0 : Fin 5) = headTailQ c i := by
  have h : suffixAt K (0 : Fin 5) = ell K 1 * ell K 2 * ell K 3 * ell K 4 := by
    change (1 : Cartan K) * ell K 1 * ell K 2 * ell K 3 * ell K 4 = _
    simp only [one_mul]
  calc
    _ = headFactor c i 1 * headFactor c i 2 * headFactor c i 3 * headFactor c i 4 := by
      simp only [nativeSuffixAt, h, map_mul, w4CartanNative_ell]
    _ = _ := by
      rw [headTailQ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_two]
      simp only [mul_assoc, nativeTail_succ_one, nativeTail_succ_two,
        nativeTail_succ_three, nativeTail_succ_four]

private theorem nativePrefix_second : nativePrefixAt c i (1 : Fin 5) = headFactor c i 0 := by
  have h : prefixAt K (1 : Fin 5) = ell K 0 := by
    change ell K 0 * 1 * 1 * 1 * 1 = _
    simp only [mul_one]
  rw [nativePrefixAt, h, w4CartanNative_ell]

private theorem nativeSuffix_second : nativeSuffixAt c i (1 : Fin 5) = nextTail c i := by
  have h : suffixAt K (1 : Fin 5) = ell K 2 * ell K 3 * ell K 4 := by
    change (1 : Cartan K) * 1 * ell K 2 * ell K 3 * ell K 4 = _
    simp only [one_mul]
  calc
    _ = headFactor c i 2 * headFactor c i 3 * headFactor c i 4 := by
      simp only [nativeSuffixAt, h, map_mul, w4CartanNative_ell]
    _ = _ := by
      rw [nextTail, Fin.prod_univ_succ, Fin.prod_univ_two, mul_assoc]
      simp only [nativeTail_succ_two, nativeTail_succ_three, nativeTail_succ_four]

private theorem nativePrefix_third :
    nativePrefixAt c i (2 : Fin 5) = headFactor c i 0 * headFactor c i 1 := by
  have h : prefixAt K (2 : Fin 5) = ell K 0 * ell K 1 := by
    change ell K 0 * ell K 1 * 1 * 1 * 1 = _
    simp only [mul_one]
  simp only [nativePrefixAt, h, map_mul, w4CartanNative_ell]

private theorem nativeSuffix_third : nativeSuffixAt c i (2 : Fin 5) = thirdTail c i := by
  have h : suffixAt K (2 : Fin 5) = ell K 3 * ell K 4 := by
    change (1 : Cartan K) * 1 * 1 * ell K 3 * ell K 4 = _
    simp only [mul_one, one_mul]
  rw [nativeSuffixAt, h, map_mul, w4CartanNative_ell, w4CartanNative_ell,
    adjacent34_tail_exact, fourthTail]

private theorem nativePrefix_fourth :
    nativePrefixAt c i (3 : Fin 5) = headFactor c i 0 * headFactor c i 1 * headFactor c i 2 := by
  have h : prefixAt K (3 : Fin 5) = ell K 0 * ell K 1 * ell K 2 := by
    change ell K 0 * ell K 1 * ell K 2 * 1 * 1 = _
    simp only [mul_one]
  simp only [nativePrefixAt, h, map_mul, w4CartanNative_ell]

private theorem nativeSuffix_fourth : nativeSuffixAt c i (3 : Fin 5) = fourthTail c i := by
  have h : suffixAt K (3 : Fin 5) = ell K 4 := by
    change (1 : Cartan K) * 1 * 1 * 1 * ell K 4 = _
    simp only [mul_one, one_mul]
  rw [nativeSuffixAt, h, w4CartanNative_ell, fourthTail]

theorem nativePrefix_fifth :
    nativePrefixAt c i (4 : Fin 5) =
      headFactor c i 0 * headFactor c i 1 * headFactor c i 2 * headFactor c i 3 := by
  have h : prefixAt K (4 : Fin 5) = ell K 0 * ell K 1 * ell K 2 * ell K 3 := by
    change ell K 0 * ell K 1 * ell K 2 * ell K 3 * 1 = _
    simp only [mul_one]
  simp only [nativePrefixAt, h, map_mul, w4CartanNative_ell]

theorem native_second_same_ideal :
    nativePivotAtIdeal c i (1 : Fin 5) = adjacentIdeal c i := by
  rw [nativePivotAtIdeal, adjacentIdeal, nativePrefix_second, nativeSuffix_second]

theorem native_third_same_ideal :
    nativePivotAtIdeal c i (2 : Fin 5) = thirdPivotIdeal c i := by
  simp only [nativePivotAtIdeal, thirdPivotIdeal, nativePrefix_third, nativeSuffix_third, mul_assoc]

theorem native_fourth_same_ideal :
    nativePivotAtIdeal c i (3 : Fin 5) = fourthPivotIdeal c i := by
  simp only [nativePivotAtIdeal, fourthPivotIdeal, nativePrefix_fourth, nativeSuffix_fourth,
    mul_assoc]

#print axioms nativePrefix_first
#print axioms nativeSuffix_first
#print axioms nativePrefix_fifth
#print axioms nativeSuffix_fifth
#print axioms native_second_same_ideal
#print axioms native_third_same_ideal
#print axioms native_fourth_same_ideal

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual
