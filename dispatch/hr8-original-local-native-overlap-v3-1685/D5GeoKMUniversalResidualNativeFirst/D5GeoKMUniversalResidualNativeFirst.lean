import D5GeoKMUniversalResidualNativeMiddle

/-! The actual first native chart: eliminate p₁ via p₁=−x′/2,
keeping the original head variable q₁. This divides only by 2 from the
coefficient field, never by a Cartan factor or a graph coordinate. -/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual
universe u
open W4NativeSpecialization
variable {K : Type u} [Field K] [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

private def firstConstant : K →+* VChart c i :=
  (w4CartanNative c i).comp MvPolynomial.C
private def invTwo : VChart c i := firstConstant c i ((2 : K)⁻¹)
private theorem invTwo_mul_two : invTwo c i * (2 : VChart c i) = 1 := by
  have hK : ((2 : K)⁻¹) * 2 = 1 := inv_mul_cancel₀ (by norm_num : (2 : K) ≠ 0)
  simpa only [invTwo, map_mul, map_one, map_ofNat] using congrArg (firstConstant c i) hK

private theorem first_y_rel :
    headScalar c i (headYPrime c i) = headW c i * headScalar c i (headTailQ c i) := by
  apply sub_eq_zero.mp
  change headMk c i (Polynomial.C (headYPrime c i)) -
    headMk c i Polynomial.X * headMk c i (Polynomial.C (headTailQ c i)) = 0
  rw [← map_mul, ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

private theorem first_xq_rel :
    headScalar c i (headXPrime c i) * headW c i +
      2 * headScalar c i (headFactor c i 0) = 0 := by
  have h : headScalar c i (headXPrime c i) * headW c i +
      headScalar c i (2 * headFactor c i 0) = 0 := by
    change headMk c i (Polynomial.C (headXPrime c i)) * headMk c i Polynomial.X +
      headMk c i (Polynomial.C (2 * headFactor c i 0)) = 0
    rw [← map_mul, ← map_add]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  simpa only [map_mul, map_ofNat] using h

def firstPFromOld : Head c i :=
  -(headScalar c i (invTwo c i) * headScalar c i (headXPrime c i))

private theorem first_inv_head : headScalar c i (invTwo c i) * (2 : Head c i) = 1 := by
  simpa only [map_mul, map_one, map_ofNat]
    using congrArg (headScalar c i) (invTwo_mul_two c i)
private theorem first_inv_uniform :
    nativeAtCoeff c i 0 (invTwo c i) * (2 : NativePivotAt c i (0 : Fin 5)) = 1 := by
  simpa only [map_mul, map_one, map_ofNat]
    using congrArg (nativeAtCoeff c i 0) (invTwo_mul_two c i)

private theorem first_forward_pq :
    firstPFromOld c i * headW c i = headScalar c i (headFactor c i 0) := by
  have h : headScalar c i (headXPrime c i) * headW c i =
      -(2 * headScalar c i (headFactor c i 0)) := by
    calc
      _ = (headScalar c i (headXPrime c i) * headW c i +
          2 * headScalar c i (headFactor c i 0)) -
            2 * headScalar c i (headFactor c i 0) := by ring
      _ = _ := by rw [first_xq_rel, zero_sub]
  calc
    _ = -(headScalar c i (invTwo c i) * (headScalar c i (headXPrime c i) * headW c i)) := by
      unfold firstPFromOld
      ring
    _ = headScalar c i (invTwo c i) * (2 * headScalar c i (headFactor c i 0)) := by
      rw [h]
      ring
    _ = _ := by rw [← mul_assoc, first_inv_head, one_mul]

private theorem first_forward_x :
    headScalar c i (headXPrime c i) +
      headScalar c i (2 * nativePrefixAt c i (0 : Fin 5)) * firstPFromOld c i = 0 := by
  simp only [nativePrefix_first, mul_one, map_ofNat, firstPFromOld]
  calc
    _ = headScalar c i (headXPrime c i) -
        (headScalar c i (invTwo c i) * 2) * headScalar c i (headXPrime c i) := by ring
    _ = 0 := by rw [first_inv_head, one_mul, sub_self]

private def firstFwVar : Bool → Head c i
  | false => firstPFromOld c i
  | true => headW c i
private def firstFwRaw : MvPolynomial Bool (VChart c i) →+* Head c i :=
  MvPolynomial.eval₂Hom (headScalar c i) (firstFwVar c i)
private theorem firstFwRaw_C (a : VChart c i) :
    firstFwRaw c i (MvPolynomial.C a) = headScalar c i a := by
  simp only [firstFwRaw, MvPolynomial.eval₂Hom_C]
private theorem firstFwRaw_X (j : Bool) :
    firstFwRaw c i (MvPolynomial.X j) = firstFwVar c i j := by
  simp only [firstFwRaw, MvPolynomial.eval₂Hom_X']
private theorem firstFwRaw_kills : nativePivotAtIdeal c i (0 : Fin 5) ≤ RingHom.ker (firstFwRaw c i) := by
  apply Ideal.span_le.mpr
  intro z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl
  · apply RingHom.mem_ker.mpr
    simp only [(firstFwRaw c i).map_sub, (firstFwRaw c i).map_mul, firstFwRaw_C, firstFwRaw_X,
      firstFwVar, first_forward_pq, sub_self]
  · apply RingHom.mem_ker.mpr
    simp only [(firstFwRaw c i).map_sub, (firstFwRaw c i).map_mul, firstFwRaw_C, firstFwRaw_X,
      firstFwVar, nativeSuffix_first, first_y_rel, sub_self]
  · apply RingHom.mem_ker.mpr
    simpa only [(firstFwRaw c i).map_add, (firstFwRaw c i).map_mul, firstFwRaw_C, firstFwRaw_X,
      firstFwVar] using first_forward_x c i

def uniformToFirstNative : NativePivotAt c i (0 : Fin 5) →+* Head c i :=
  Ideal.Quotient.lift (nativePivotAtIdeal c i (0 : Fin 5)) (firstFwRaw c i)
    (fun _ h => RingHom.mem_ker.mp (firstFwRaw_kills c i h))
private theorem uniformToFirstNative_C (a : VChart c i) :
    uniformToFirstNative c i (nativeAtCoeff c i 0 a) = headScalar c i a := by
  simpa only [uniformToFirstNative, nativeAtCoeff, nativeAtMk, RingHom.comp_apply,
    Ideal.Quotient.lift_mk] using firstFwRaw_C c i a
private theorem uniformToFirstNative_P :
    uniformToFirstNative c i (nativeAtP c i 0) = firstPFromOld c i := by
  simpa only [uniformToFirstNative, nativeAtP, nativeAtMk, Ideal.Quotient.lift_mk, firstFwVar]
    using firstFwRaw_X c i false
private theorem uniformToFirstNative_Q :
    uniformToFirstNative c i (nativeAtQ c i 0) = headW c i := by
  simpa only [uniformToFirstNative, nativeAtQ, nativeAtMk, Ideal.Quotient.lift_mk, firstFwVar]
    using firstFwRaw_X c i true

private theorem uniform_first_x :
    nativeAtCoeff c i 0 (headXPrime c i) = -(2 * nativeAtP c i 0) := by
  have h : nativeAtCoeff c i 0 (headXPrime c i) + 2 * nativeAtP c i 0 = 0 := by
    simpa only [nativePrefix_first, mul_one, map_ofNat] using nativeAt_x c i (0 : Fin 5)
  calc
    _ = (nativeAtCoeff c i 0 (headXPrime c i) + 2 * nativeAtP c i 0) -
        2 * nativeAtP c i 0 := by ring
    _ = _ := by rw [h, zero_sub]

private theorem first_backward_x :
    nativeAtCoeff c i 0 (headXPrime c i) * nativeAtQ c i 0 +
      nativeAtCoeff c i 0 (2 * headFactor c i 0) = 0 := by
  rw [uniform_first_x, map_mul, map_ofNat]
  calc
    _ = -(2 * (nativeAtP c i 0 * nativeAtQ c i 0)) + 2 * nativeAtCoeff c i 0 (headFactor c i 0) := by
      ring
    _ = _ := by rw [nativeAt_pq, neg_add_cancel]

private def firstBwRaw : Polynomial (VChart c i) →+* NativePivotAt c i (0 : Fin 5) :=
  Polynomial.eval₂RingHom (nativeAtCoeff c i 0) (nativeAtQ c i 0)
private theorem firstBwRaw_C (a : VChart c i) :
    firstBwRaw c i (Polynomial.C a) = nativeAtCoeff c i 0 a := by
  simp only [firstBwRaw, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
private theorem firstBwRaw_X : firstBwRaw c i Polynomial.X = nativeAtQ c i 0 := by
  simp only [firstBwRaw, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
private theorem firstBwRaw_kills : headIdeal c i ≤ RingHom.ker (firstBwRaw c i) := by
  apply Ideal.span_le.mpr
  intro z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl
  · apply RingHom.mem_ker.mpr
    rw [map_sub, map_mul, firstBwRaw_C, firstBwRaw_X, firstBwRaw_C, ← nativeSuffix_first]
    exact sub_eq_zero.mpr (nativeAt_y c i 0)
  · apply RingHom.mem_ker.mpr
    simpa only [(firstBwRaw c i).map_add, (firstBwRaw c i).map_mul, firstBwRaw_C, firstBwRaw_X]
      using first_backward_x c i

def firstNativeToUniform : Head c i →+* NativePivotAt c i (0 : Fin 5) :=
  Ideal.Quotient.lift (headIdeal c i) (firstBwRaw c i)
    (fun _ h => RingHom.mem_ker.mp (firstBwRaw_kills c i h))
private theorem firstNativeToUniform_C (a : VChart c i) :
    firstNativeToUniform c i (headScalar c i a) = nativeAtCoeff c i 0 a := by
  simpa only [firstNativeToUniform, headScalar, headMk, RingHom.comp_apply, Ideal.Quotient.lift_mk]
    using firstBwRaw_C c i a
private theorem firstNativeToUniform_Q :
    firstNativeToUniform c i (headW c i) = nativeAtQ c i 0 := by
  simpa only [firstNativeToUniform, headW, headMk, Ideal.Quotient.lift_mk] using firstBwRaw_X c i

private theorem firstNativeToUniform_P :
    firstNativeToUniform c i (firstPFromOld c i) = nativeAtP c i 0 := by
  simp only [firstPFromOld, map_neg, map_mul, firstNativeToUniform_C, uniform_first_x]
  calc
    _ = (nativeAtCoeff c i 0 (invTwo c i) * 2) * nativeAtP c i 0 := by ring
    _ = _ := by rw [first_inv_uniform, one_mul]

theorem uniformToFirstNative_comp :
    (uniformToFirstNative c i).comp (firstNativeToUniform c i) = RingHom.id (Head c i) := by
  apply Ideal.Quotient.ringHom_ext
  apply Polynomial.ringHom_ext
  · intro a
    change uniformToFirstNative c i (firstNativeToUniform c i (headScalar c i a)) = _
    rw [firstNativeToUniform_C, uniformToFirstNative_C]
  · change uniformToFirstNative c i (firstNativeToUniform c i (headW c i)) = _
    rw [firstNativeToUniform_Q, uniformToFirstNative_Q]

theorem firstNativeToUniform_comp :
    (firstNativeToUniform c i).comp (uniformToFirstNative c i) =
      RingHom.id (NativePivotAt c i (0 : Fin 5)) := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro a
    change firstNativeToUniform c i (uniformToFirstNative c i (nativeAtCoeff c i 0 a)) = _
    rw [uniformToFirstNative_C, firstNativeToUniform_C]
  · intro j
    cases j
    · change firstNativeToUniform c i (uniformToFirstNative c i (nativeAtP c i 0)) = _
      rw [uniformToFirstNative_P, firstNativeToUniform_P]
    · change firstNativeToUniform c i (uniformToFirstNative c i (nativeAtQ c i 0)) = _
      rw [uniformToFirstNative_Q, firstNativeToUniform_Q]

def nativeFirst_original_equiv : NativePivotAt c i (0 : Fin 5) ≃+* Head c i :=
  RingEquiv.ofRingHom (uniformToFirstNative c i) (firstNativeToUniform c i)
    (uniformToFirstNative_comp c i) (firstNativeToUniform_comp c i)

#print axioms uniformToFirstNative
#print axioms firstNativeToUniform
#print axioms uniformToFirstNative_comp
#print axioms firstNativeToUniform_comp
#print axioms nativeFirst_original_equiv

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual
