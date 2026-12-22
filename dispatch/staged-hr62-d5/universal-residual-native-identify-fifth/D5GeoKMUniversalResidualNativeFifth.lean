import D5GeoKMUniversalResidualNativeMiddle
import D5GeoKMLastPivotRelators

/-! The actual terminal native chart, including the exceptional fiber:
eliminate q₅ by q₅=y′, without inverting any coordinate. The two original
polynomial relations of FifthPivot are exactly the two remaining ones. -/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual
universe u
variable {K : Type u} [Field K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

private def fifthMkNative : Polynomial (VChart c i) →+* FifthPivot c i :=
  Ideal.Quotient.mk (fifthPivotIdeal c i)
def fifthScalarNative : VChart c i →+* FifthPivot c i :=
  (fifthMkNative c i).comp Polynomial.C

private theorem fifth_p_rel :
    fifthPivotP c i * fifthScalarNative c i (headYPrime c i) =
      fifthScalarNative c i (headFactor c i 4) := by
  apply sub_eq_zero.mp
  change fifthMkNative c i Polynomial.X *
    fifthMkNative c i (Polynomial.C (headYPrime c i)) -
      fifthMkNative c i (Polynomial.C (headFactor c i 4)) = 0
  rw [← map_mul, ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

private theorem fifth_x_rel :
    fifthScalarNative c i (headXPrime c i) +
      fifthScalarNative c i (2 * nativePrefixAt c i (4 : Fin 5)) * fifthPivotP c i = 0 := by
  have h : fifthScalarNative c i (headXPrime c i) +
      fifthScalarNative c i ((((2 * headFactor c i 0) * headFactor c i 1) *
        headFactor c i 2) * headFactor c i 3) * fifthPivotP c i = 0 := by
    change fifthMkNative c i (Polynomial.C (headXPrime c i)) +
      fifthMkNative c i (Polynomial.C ((((2 * headFactor c i 0) * headFactor c i 1) *
        headFactor c i 2) * headFactor c i 3)) * fifthMkNative c i Polynomial.X = 0
    rw [← map_mul, ← map_add]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  simpa only [nativePrefix_fifth, mul_assoc] using h

private theorem uniform_fifth_y :
    nativeAtCoeff c i (4 : Fin 5) (headYPrime c i) = nativeAtQ c i (4 : Fin 5) := by
  have h := nativeAt_y c i (4 : Fin 5)
  simpa only [nativeSuffix_fifth, map_one, mul_one] using h

private def fifthFwVar : Bool → FifthPivot c i
  | false => fifthPivotP c i
  | true => fifthScalarNative c i (headYPrime c i)
private def fifthFwRaw : MvPolynomial Bool (VChart c i) →+* FifthPivot c i :=
  MvPolynomial.eval₂Hom (fifthScalarNative c i) (fifthFwVar c i)
private theorem fifthFwRaw_C (a : VChart c i) :
    fifthFwRaw c i (MvPolynomial.C a) = fifthScalarNative c i a := by
  simp only [fifthFwRaw, MvPolynomial.eval₂Hom_C]
private theorem fifthFwRaw_X (j : Bool) :
    fifthFwRaw c i (MvPolynomial.X j) = fifthFwVar c i j := by
  simp only [fifthFwRaw, MvPolynomial.eval₂Hom_X']
private theorem fifthFwRaw_kills : nativePivotAtIdeal c i (4 : Fin 5) ≤ RingHom.ker (fifthFwRaw c i) := by
  apply Ideal.span_le.mpr
  intro z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl
  · apply RingHom.mem_ker.mpr
    simp only [(fifthFwRaw c i).map_sub, (fifthFwRaw c i).map_mul, fifthFwRaw_C, fifthFwRaw_X,
      fifthFwVar, fifth_p_rel, sub_self]
  · apply RingHom.mem_ker.mpr
    simp only [(fifthFwRaw c i).map_sub, (fifthFwRaw c i).map_mul, fifthFwRaw_C, fifthFwRaw_X,
      fifthFwVar, nativeSuffix_fifth, map_one, mul_one, sub_self]
  · apply RingHom.mem_ker.mpr
    simpa only [(fifthFwRaw c i).map_add, (fifthFwRaw c i).map_mul, fifthFwRaw_C, fifthFwRaw_X,
      fifthFwVar] using fifth_x_rel c i

def uniformToFifthNative : NativePivotAt c i (4 : Fin 5) →+* FifthPivot c i :=
  Ideal.Quotient.lift (nativePivotAtIdeal c i (4 : Fin 5)) (fifthFwRaw c i)
    (fun _ h => RingHom.mem_ker.mp (fifthFwRaw_kills c i h))
private theorem uniformToFifthNative_C (a : VChart c i) :
    uniformToFifthNative c i (nativeAtCoeff c i 4 a) = fifthScalarNative c i a := by
  simpa only [uniformToFifthNative, nativeAtCoeff, nativeAtMk, RingHom.comp_apply,
    Ideal.Quotient.lift_mk] using fifthFwRaw_C c i a
private theorem uniformToFifthNative_P :
    uniformToFifthNative c i (nativeAtP c i 4) = fifthPivotP c i := by
  simpa only [uniformToFifthNative, nativeAtP, nativeAtMk, Ideal.Quotient.lift_mk, fifthFwVar]
    using fifthFwRaw_X c i false
private theorem uniformToFifthNative_Q :
    uniformToFifthNative c i (nativeAtQ c i 4) = fifthScalarNative c i (headYPrime c i) := by
  simpa only [uniformToFifthNative, nativeAtQ, nativeAtMk, Ideal.Quotient.lift_mk, fifthFwVar]
    using fifthFwRaw_X c i true

private def fifthBwRaw : Polynomial (VChart c i) →+* NativePivotAt c i (4 : Fin 5) :=
  Polynomial.eval₂RingHom (nativeAtCoeff c i 4) (nativeAtP c i 4)
private theorem fifthBwRaw_C (a : VChart c i) :
    fifthBwRaw c i (Polynomial.C a) = nativeAtCoeff c i 4 a := by
  simp only [fifthBwRaw, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
private theorem fifthBwRaw_X : fifthBwRaw c i Polynomial.X = nativeAtP c i 4 := by
  simp only [fifthBwRaw, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
private theorem fifthBwRaw_kills : fifthPivotIdeal c i ≤ RingHom.ker (fifthBwRaw c i) := by
  apply Ideal.span_le.mpr
  intro z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl
  · apply RingHom.mem_ker.mpr
    rw [map_sub, map_mul, fifthBwRaw_C, fifthBwRaw_X, fifthBwRaw_C, uniform_fifth_y]
    exact sub_eq_zero.mpr (nativeAt_pq c i 4)
  · apply RingHom.mem_ker.mpr
    have h := nativeAt_x c i (4 : Fin 5)
    simpa only [fifthBwRaw_C, fifthBwRaw_X, map_add, map_mul, map_ofNat, nativePrefix_fifth,
      mul_assoc] using h

def fifthNativeToUniform : FifthPivot c i →+* NativePivotAt c i (4 : Fin 5) :=
  Ideal.Quotient.lift (fifthPivotIdeal c i) (fifthBwRaw c i)
    (fun _ h => RingHom.mem_ker.mp (fifthBwRaw_kills c i h))
private theorem fifthNativeToUniform_C (a : VChart c i) :
    fifthNativeToUniform c i (fifthScalarNative c i a) = nativeAtCoeff c i 4 a := by
  simpa only [fifthNativeToUniform, fifthScalarNative, fifthMkNative, RingHom.comp_apply,
    Ideal.Quotient.lift_mk] using fifthBwRaw_C c i a
private theorem fifthNativeToUniform_P :
    fifthNativeToUniform c i (fifthPivotP c i) = nativeAtP c i 4 := by
  simpa only [fifthNativeToUniform, fifthPivotP, Ideal.Quotient.lift_mk] using fifthBwRaw_X c i

theorem uniformToFifthNative_comp :
    (uniformToFifthNative c i).comp (fifthNativeToUniform c i) = RingHom.id (FifthPivot c i) := by
  apply Ideal.Quotient.ringHom_ext
  apply Polynomial.ringHom_ext
  · intro a
    change uniformToFifthNative c i (fifthNativeToUniform c i (fifthScalarNative c i a)) = _
    rw [fifthNativeToUniform_C, uniformToFifthNative_C]
  · change uniformToFifthNative c i (fifthNativeToUniform c i (fifthPivotP c i)) = _
    rw [fifthNativeToUniform_P, uniformToFifthNative_P]

theorem fifthNativeToUniform_comp :
    (fifthNativeToUniform c i).comp (uniformToFifthNative c i) =
      RingHom.id (NativePivotAt c i (4 : Fin 5)) := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro a
    change fifthNativeToUniform c i (uniformToFifthNative c i (nativeAtCoeff c i 4 a)) = _
    rw [uniformToFifthNative_C, fifthNativeToUniform_C]
  · intro j
    cases j
    · change fifthNativeToUniform c i (uniformToFifthNative c i (nativeAtP c i 4)) = _
      rw [uniformToFifthNative_P, fifthNativeToUniform_P]
    · change fifthNativeToUniform c i (uniformToFifthNative c i (nativeAtQ c i 4)) = _
      rw [uniformToFifthNative_Q, fifthNativeToUniform_C, uniform_fifth_y]

def nativeFifth_original_equiv : NativePivotAt c i (4 : Fin 5) ≃+* FifthPivot c i :=
  RingEquiv.ofRingHom (uniformToFifthNative c i) (fifthNativeToUniform c i)
    (uniformToFifthNative_comp c i) (fifthNativeToUniform_comp c i)

#print axioms uniformToFifthNative
#print axioms fifthNativeToUniform
#print axioms uniformToFifthNative_comp
#print axioms fifthNativeToUniform_comp
#print axioms nativeFifth_original_equiv

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual
