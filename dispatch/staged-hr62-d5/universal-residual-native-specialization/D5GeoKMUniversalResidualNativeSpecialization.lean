import D5GeoKMUniversalResidualOldMap
import D5GeoKMW4NativeSpecialization

/-! The actual old v-chart specialization, uniformly in its five residual
pivot presentations. The base map is the already pinned native old map
(and its exact ordered Cartan factors), not a freshly chosen base.
Identification with the separately implemented native chart rings and
the base-change universal property are subsequent statements. -/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual
universe u
open W4Universal W4NativeSpecialization
variable {K : Type u} [Field K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

def nativePrefixAt (r : Fin 5) : VChart c i := w4CartanNative c i (prefixAt K r)
def nativeSuffixAt (r : Fin 5) : VChart c i := w4CartanNative c i (suffixAt K r)

def nativePivotAtIdeal (r : Fin 5) : Ideal (MvPolynomial Bool (VChart c i)) :=
  Ideal.span ({MvPolynomial.X false * MvPolynomial.X true -
      MvPolynomial.C (headFactor c i r),
    MvPolynomial.C (headYPrime c i) - MvPolynomial.X true *
      MvPolynomial.C (nativeSuffixAt c i r),
    MvPolynomial.C (headXPrime c i) + MvPolynomial.C (2 * nativePrefixAt c i r) *
      MvPolynomial.X false} : Set (MvPolynomial Bool (VChart c i)))
abbrev NativePivotAt (r : Fin 5) := MvPolynomial Bool (VChart c i) ⧸ nativePivotAtIdeal c i r
def nativeAtMk (r : Fin 5) : MvPolynomial Bool (VChart c i) →+* NativePivotAt c i r :=
  Ideal.Quotient.mk (nativePivotAtIdeal c i r)
def nativeAtCoeff (r : Fin 5) : VChart c i →+* NativePivotAt c i r :=
  (nativeAtMk c i r).comp MvPolynomial.C
def nativeAtP (r : Fin 5) : NativePivotAt c i r := nativeAtMk c i r (MvPolynomial.X false)
def nativeAtQ (r : Fin 5) : NativePivotAt c i r := nativeAtMk c i r (MvPolynomial.X true)

theorem nativeAt_pq (r : Fin 5) :
    nativeAtP c i r * nativeAtQ c i r = nativeAtCoeff c i r (headFactor c i r) := by
  apply sub_eq_zero.mp
  change nativeAtMk c i r (MvPolynomial.X false) * nativeAtMk c i r (MvPolynomial.X true) -
    nativeAtMk c i r (MvPolynomial.C (headFactor c i r)) = 0
  rw [← map_mul, ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

theorem nativeAt_y (r : Fin 5) :
    nativeAtCoeff c i r (headYPrime c i) =
      nativeAtQ c i r * nativeAtCoeff c i r (nativeSuffixAt c i r) := by
  apply sub_eq_zero.mp
  change nativeAtMk c i r (MvPolynomial.C (headYPrime c i)) -
    nativeAtMk c i r (MvPolynomial.X true) *
      nativeAtMk c i r (MvPolynomial.C (nativeSuffixAt c i r)) = 0
  rw [← map_mul, ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

theorem nativeAt_x (r : Fin 5) :
    nativeAtCoeff c i r (headXPrime c i) +
      nativeAtCoeff c i r (2 * nativePrefixAt c i r) * nativeAtP c i r = 0 := by
  change nativeAtMk c i r (MvPolynomial.C (headXPrime c i)) +
    nativeAtMk c i r (MvPolynomial.C (2 * nativePrefixAt c i r)) *
      nativeAtMk c i r (MvPolynomial.X false) = 0
  rw [← map_mul, ← map_add]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

private def nativeAtVar (r : Fin 5) : Bool → NativePivotAt c i r
  | false => nativeAtP c i r
  | true => nativeAtQ c i r
private def nativeAtRaw (r : Fin 5) : PivotPoly K →+* NativePivotAt c i r :=
  MvPolynomial.eval₂Hom ((nativeAtCoeff c i r).comp (w4CartanNative c i)) (nativeAtVar c i r)
private theorem nativeAtRaw_C (r : Fin 5) (a : Cartan K) :
    nativeAtRaw c i r (MvPolynomial.C a) = nativeAtCoeff c i r (w4CartanNative c i a) := by
  simp only [nativeAtRaw, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
private theorem nativeAtRaw_X (r : Fin 5) (j : Bool) :
    nativeAtRaw c i r (MvPolynomial.X j) = nativeAtVar c i r j := by
  simp only [nativeAtRaw, MvPolynomial.eval₂Hom_X']
private theorem nativeAtRaw_kills (r : Fin 5) :
    pivotAtIdeal K r ≤ RingHom.ker (nativeAtRaw c i r) := by
  apply Ideal.span_le.mpr
  intro z hz
  have e : z = MvPolynomial.X false * MvPolynomial.X true - MvPolynomial.C (ell K r) :=
    Set.mem_singleton_iff.mp hz
  subst z
  apply RingHom.mem_ker.mpr
  rw [map_sub, map_mul, nativeAtRaw_C, nativeAtRaw_X, nativeAtRaw_X, w4CartanNative_ell]
  exact sub_eq_zero.mpr (nativeAt_pq c i r)

def residualNative (r : Fin 5) : EAt K r →+* NativePivotAt c i r :=
  Ideal.Quotient.lift (pivotAtIdeal K r) (nativeAtRaw c i r)
    (fun _ h => RingHom.mem_ker.mp (nativeAtRaw_kills c i r h))
theorem residualNative_C (r : Fin 5) (a : Cartan K) :
    residualNative c i r (eAtCoeff K r a) = nativeAtCoeff c i r (w4CartanNative c i a) := by
  simpa only [residualNative, eAtCoeff, eAtMk, RingHom.comp_apply, Ideal.Quotient.lift_mk]
    using nativeAtRaw_C c i r a
theorem residualNative_P (r : Fin 5) :
    residualNative c i r (pAt K r) = nativeAtP c i r := by
  simpa only [residualNative, pAt, eAtMk, Ideal.Quotient.lift_mk, nativeAtVar]
    using nativeAtRaw_X c i r false
theorem residualNative_Q (r : Fin 5) :
    residualNative c i r (qAt K r) = nativeAtQ c i r := by
  simpa only [residualNative, qAt, eAtMk, Ideal.Quotient.lift_mk, nativeAtVar]
    using nativeAtRaw_X c i r true

theorem residualNative_oldX (r : Fin 5) :
    nativeAtCoeff c i r (headXPrime c i) = residualNative c i r (oldXAt K r) := by
  simp only [oldXAt, map_neg, map_mul, map_ofNat, residualNative_C, residualNative_P]
  let t : NativePivotAt c i r := 2 * nativeAtCoeff c i r (nativePrefixAt c i r) * nativeAtP c i r
  change nativeAtCoeff c i r (headXPrime c i) = -t
  have h : nativeAtCoeff c i r (headXPrime c i) + t = 0 := by
    simpa only [t, map_mul, map_ofNat] using nativeAt_x c i r
  calc
    _ = (nativeAtCoeff c i r (headXPrime c i) + t) + -t := by
      rw [add_assoc, add_neg_cancel, add_zero]
    _ = _ := by rw [h, zero_add]

theorem residualNative_oldY (r : Fin 5) :
    nativeAtCoeff c i r (headYPrime c i) = residualNative c i r (oldYAt K r) := by
  rw [oldYAt, map_mul, residualNative_Q, residualNative_C]
  exact nativeAt_y c i r

theorem residualNative_old_square (r : Fin 5) :
    (nativeAtCoeff c i r).comp (w4OldNative c i) =
      (residualNative c i r).comp (oldToResidual K r) := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro a
    change nativeAtCoeff c i r (w4OldNative c i (oldVCoeff K a)) =
      residualNative c i r (oldToResidual K r (oldVCoeff K a))
    rw [w4OldNative_C, oldToResidual_C, residualNative_C]
  · intro j
    cases j
    · change nativeAtCoeff c i r (w4OldNative c i (oldVX K)) =
        residualNative c i r (oldToResidual K r (oldVX K))
      rw [w4OldNative_X, oldToResidual_X, ← residualNative_oldX]
    · change nativeAtCoeff c i r (w4OldNative c i (oldVY K)) =
        residualNative c i r (oldToResidual K r (oldVY K))
      rw [w4OldNative_Y, oldToResidual_Y, ← residualNative_oldY]

#print axioms nativeAt_pq
#print axioms nativeAt_y
#print axioms nativeAt_x
#print axioms residualNative_C
#print axioms residualNative_P
#print axioms residualNative_Q
#print axioms residualNative_old_square

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual
