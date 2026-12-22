import D5GeoKMW4AmbientProduct
import D5GeoKMAdjacent34ResidualOverlap

/-!
The literal specialization square for the fourth Katz–Morrison pivot.
The universal Cartan variables specialize to the same ordered marked roots
and old U, x′, y′ specialize to the already accepted native v-chart.
This calculation is before any localization and includes the exceptional
locus. It is the needed scaffold for the relative pushout, not an assertion
that the completion commutes with a schematic image.
-/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.W4NativeSpecialization
open W4Universal
universe u
variable {K : Type u} [Field K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

private def nativeRootScalars : K →+* VChart c i :=
  (vChartScalar c i).comp ((Ideal.Quotient.mk (Local.equation c)).comp MvPowerSeries.C)

private def nativeCartanVar : Option (Fin 5) → VChart c i
  | none => coord (actual c i)
  | some j => vChartRoot c i j

def w4CartanNative : Cartan K →+* VChart c i :=
  MvPolynomial.eval₂Hom (nativeRootScalars c i) (nativeCartanVar c i)

theorem w4CartanNative_ell (j : Fin 5) :
    w4CartanNative c i (ell K j) = headFactor c i j := by
  simp only [ell, w4CartanNative, map_add, MvPolynomial.eval₂Hom_X', nativeCartanVar, headFactor]

private theorem w4CartanNative_head :
    w4CartanNative c i (headProduct K) =
      (headFactor c i 0 * headFactor c i 1) * headFactor c i 2 := by
  simp only [headProduct, map_mul, w4CartanNative_ell]

theorem w4CartanNative_prod :
    w4CartanNative c i (vProduct K) = headPv c i := by
  rw [vProduct, map_mul, map_mul, w4CartanNative_head, w4CartanNative_ell, w4CartanNative_ell,
    headPv, Fin.prod_univ_five]

private def nativeOldVarRead : Bool → VChart c i
  | false => headXPrime c i
  | true => headYPrime c i
private def nativeOldRaw : OldVPoly K →+* VChart c i :=
  MvPolynomial.eval₂Hom (w4CartanNative c i) (nativeOldVarRead c i)

private theorem nativeOldRaw_C (a : Cartan K) :
    nativeOldRaw c i (MvPolynomial.C a) = w4CartanNative c i a := by
  simp only [nativeOldRaw, MvPolynomial.eval₂Hom_C]
private theorem nativeOldRaw_X (j : Bool) :
    nativeOldRaw c i (MvPolynomial.X j) = nativeOldVarRead c i j := by
  simp only [nativeOldRaw, MvPolynomial.eval₂Hom_X']

private theorem nativeOldRaw_kills : oldVChartIdeal K ≤ RingHom.ker (nativeOldRaw c i) := by
  apply Ideal.span_le.mpr
  intro z hz
  have e : z = MvPolynomial.X false * MvPolynomial.X true +
      MvPolynomial.C (2 * vProduct K) := Set.mem_singleton_iff.mp hz
  subst z
  apply RingHom.mem_ker.mpr
  simp only [map_add, map_mul, nativeOldRaw_C, nativeOldRaw_X, nativeOldVarRead, map_ofNat,
    w4CartanNative_prod]
  exact actual_head_factor_equation c i

def w4OldNative : OldVChart K →+* VChart c i :=
  Ideal.Quotient.lift (oldVChartIdeal K) (nativeOldRaw c i)
    (fun _ h => RingHom.mem_ker.mp (nativeOldRaw_kills c i h))

theorem w4OldNative_C (a : Cartan K) :
    w4OldNative c i (oldVCoeff K a) = w4CartanNative c i a := by
  simpa only [w4OldNative, oldVCoeff, oldVMk, RingHom.comp_apply, Ideal.Quotient.lift_mk]
    using nativeOldRaw_C c i a
theorem w4OldNative_X : w4OldNative c i (oldVX K) = headXPrime c i := by
  simpa only [w4OldNative, oldVX, oldVMk, Ideal.Quotient.lift_mk, nativeOldVarRead]
    using nativeOldRaw_X c i false
theorem w4OldNative_Y : w4OldNative c i (oldVY K) = headYPrime c i := by
  simpa only [w4OldNative, oldVY, oldVMk, Ideal.Quotient.lift_mk, nativeOldVarRead]
    using nativeOldRaw_X c i true

variable (K) in
def w4UniversalOldToPivot : OldVChart K →+* E4 K :=
  (ambientToE4 K).comp (w4ProductOldBase K)

private def universeOldVarRead (K : Type u) [Field K] : Bool → B4 K
  | false => bVar K OldVar.xPrime
  | true => bVar K OldVar.yPrime

private theorem productOldRead_C (a : Cartan K) :
    w4ProductOldBase K (oldVCoeff K a) = bCoeff K a := by
  change MvPolynomial.eval₂Hom (bCoeff K) (universeOldVarRead K) (MvPolynomial.C a) = _
  exact MvPolynomial.eval₂Hom_C _ _ _
private theorem productOldRead_X :
    w4ProductOldBase K (oldVX K) = bVar K OldVar.xPrime := by
  change MvPolynomial.eval₂Hom (bCoeff K) (universeOldVarRead K) (MvPolynomial.X false) = _
  exact MvPolynomial.eval₂Hom_X' _ _ _
private theorem productOldRead_Y :
    w4ProductOldBase K (oldVY K) = bVar K OldVar.yPrime := by
  change MvPolynomial.eval₂Hom (bCoeff K) (universeOldVarRead K) (MvPolynomial.X true) = _
  exact MvPolynomial.eval₂Hom_X' _ _ _

theorem w4UniversalOldToPivot_C (a : Cartan K) :
    w4UniversalOldToPivot K (oldVCoeff K a) = eCoeff K a := by
  change ambientToE4 K (w4ProductOldBase K (oldVCoeff K a)) = _
  rw [productOldRead_C, universal_w4_read_coeff]
theorem w4UniversalOldToPivot_X :
    w4UniversalOldToPivot K (oldVX K) = ratioValue K OldVar.xPrime := by
  change ambientToE4 K (w4ProductOldBase K (oldVX K)) = _
  rw [productOldRead_X, universal_w4_read_ratio]
theorem w4UniversalOldToPivot_Y :
    w4UniversalOldToPivot K (oldVY K) = ratioValue K OldVar.yPrime := by
  change ambientToE4 K (w4ProductOldBase K (oldVY K)) = _
  rw [productOldRead_Y, universal_w4_read_ratio]

private theorem nativeFourth_pq :
    fourthPivotP c i * fourthPivotQ c i = fourthPivotScalar c i (headFactor c i 3) := by
  apply sub_eq_zero.mp
  change fourthPivotMk c i (MvPolynomial.X false) * fourthPivotMk c i (MvPolynomial.X true) -
    fourthPivotMk c i (MvPolynomial.C (headFactor c i 3)) = 0
  rw [← map_mul, ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
private theorem nativeFourth_y :
    fourthPivotScalar c i (headYPrime c i) =
      fourthPivotQ c i * fourthPivotScalar c i (headFactor c i 4) := by
  apply sub_eq_zero.mp
  change fourthPivotMk c i (MvPolynomial.C (headYPrime c i)) -
    fourthPivotMk c i (MvPolynomial.X true) * fourthPivotMk c i (MvPolynomial.C (fourthTail c i)) = 0
  rw [← map_mul, ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
private theorem nativeFourth_x :
    fourthPivotScalar c i (headXPrime c i) +
      fourthPivotScalar c i (((2 * headFactor c i 0) * headFactor c i 1) * headFactor c i 2) *
        fourthPivotP c i = 0 := by
  change fourthPivotMk c i (MvPolynomial.C (headXPrime c i)) +
    fourthPivotMk c i (MvPolynomial.C (((2 * headFactor c i 0) * headFactor c i 1) *
      headFactor c i 2)) * fourthPivotMk c i (MvPolynomial.X false) = 0
  rw [← map_mul, ← map_add]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

private def nativePivotRead : Bool → FourthPivot c i
  | false => fourthPivotP c i
  | true => fourthPivotQ c i
private def nativePivotRaw : PivotPoly K →+* FourthPivot c i :=
  MvPolynomial.eval₂Hom ((fourthPivotScalar c i).comp (w4CartanNative c i)) (nativePivotRead c i)
private theorem nativePivotRaw_C (a : Cartan K) :
    nativePivotRaw c i (MvPolynomial.C a) = fourthPivotScalar c i (w4CartanNative c i a) := by
  simp only [nativePivotRaw, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
private theorem nativePivotRaw_X (j : Bool) :
    nativePivotRaw c i (MvPolynomial.X j) = nativePivotRead c i j := by
  simp only [nativePivotRaw, MvPolynomial.eval₂Hom_X']

private theorem nativePivotRaw_kills : pivotIdeal K ≤ RingHom.ker (nativePivotRaw c i) := by
  apply Ideal.span_le.mpr
  intro z hz
  have e : z = MvPolynomial.X false * MvPolynomial.X true - MvPolynomial.C (ell K 3) :=
    Set.mem_singleton_iff.mp hz
  subst z
  apply RingHom.mem_ker.mpr
  rw [map_sub, map_mul, nativePivotRaw_C, nativePivotRaw_X, nativePivotRaw_X, w4CartanNative_ell]
  exact sub_eq_zero.mpr (nativeFourth_pq c i)

def w4PivotNative : E4 K →+* FourthPivot c i :=
  Ideal.Quotient.lift (pivotIdeal K) (nativePivotRaw c i)
    (fun _ h => RingHom.mem_ker.mp (nativePivotRaw_kills c i h))

theorem w4PivotNative_C (a : Cartan K) :
    w4PivotNative c i (eCoeff K a) = fourthPivotScalar c i (w4CartanNative c i a) := by
  simpa only [w4PivotNative, eCoeff, eMk, RingHom.comp_apply, Ideal.Quotient.lift_mk]
    using nativePivotRaw_C c i a
theorem w4PivotNative_P : w4PivotNative c i (p4 K) = fourthPivotP c i := by
  simpa only [w4PivotNative, p4, eMk, Ideal.Quotient.lift_mk, nativePivotRead]
    using nativePivotRaw_X c i false
theorem w4PivotNative_Q : w4PivotNative c i (q4 K) = fourthPivotQ c i := by
  simpa only [w4PivotNative, q4, eMk, Ideal.Quotient.lift_mk, nativePivotRead]
    using nativePivotRaw_X c i true

private theorem nativeFourth_x_as_w4 :
    fourthPivotScalar c i (headXPrime c i) = w4PivotNative c i (ratioValue K OldVar.xPrime) := by
  have h := nativeFourth_x c i
  simp only [ratioValue, map_neg, map_mul, map_ofNat, w4PivotNative_C, w4PivotNative_P,
    w4CartanNative_head]
  let t : FourthPivot c i :=
    2 * (fourthPivotScalar c i (headFactor c i 0) * fourthPivotScalar c i (headFactor c i 1) *
      fourthPivotScalar c i (headFactor c i 2)) * fourthPivotP c i
  change fourthPivotScalar c i (headXPrime c i) = -t
  have h' : fourthPivotScalar c i (headXPrime c i) + t = 0 := by
    simpa only [t, map_mul, map_ofNat, mul_assoc] using h
  calc
    _ = (fourthPivotScalar c i (headXPrime c i) + t) + -t := by
      rw [add_assoc, add_neg_cancel, add_zero]
    _ = _ := by rw [h', zero_add]

theorem w4Native_old_square :
    (fourthPivotScalar c i).comp (w4OldNative c i) =
      (w4PivotNative c i).comp (w4UniversalOldToPivot K) := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro a
    change fourthPivotScalar c i (w4OldNative c i (oldVCoeff K a)) =
      w4PivotNative c i (w4UniversalOldToPivot K (oldVCoeff K a))
    rw [w4OldNative_C, w4UniversalOldToPivot_C, w4PivotNative_C]
  · intro j
    cases j
    · change fourthPivotScalar c i (w4OldNative c i (oldVX K)) =
        w4PivotNative c i (w4UniversalOldToPivot K (oldVX K))
      rw [w4OldNative_X, w4UniversalOldToPivot_X]
      exact nativeFourth_x_as_w4 c i
    · change fourthPivotScalar c i (w4OldNative c i (oldVY K)) =
        w4PivotNative c i (w4UniversalOldToPivot K (oldVY K))
      rw [w4OldNative_Y, w4UniversalOldToPivot_Y]
      change fourthPivotScalar c i (headYPrime c i) =
        w4PivotNative c i (q4 K * eCoeff K (ell K 4))
      rw [map_mul, w4PivotNative_Q, w4PivotNative_C, w4CartanNative_ell]
      exact nativeFourth_y c i

#print axioms w4CartanNative_ell
#print axioms w4CartanNative_prod
#print axioms w4OldNative
#print axioms w4PivotNative
#print axioms w4Native_old_square

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.W4NativeSpecialization
end
