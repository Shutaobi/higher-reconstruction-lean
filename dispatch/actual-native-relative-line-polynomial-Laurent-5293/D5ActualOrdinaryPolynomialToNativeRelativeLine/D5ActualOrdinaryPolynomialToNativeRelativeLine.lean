import HROriginalKMMarkedP1Native

/-! Polynomial/Laurent reads for the standard native marked P¹
over an arbitrary commutative base, including a Cartan wall quotient.
The two arrows are the actual positive and reciprocal charts. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
open Polynomial (C X)
universe u
variable (R : Type u) [CommRing R]

abbrev NativeOrdinaryLineLaurent := Localization.Away (X : Polynomial R)

def nativeOrdinaryLinePolynomialRead : Polynomial R →+* LineAffineRing R :=
  Polynomial.eval₂RingHom MvPolynomial.C (lineX R)

theorem nativeOrdinaryLinePolynomialRead_C (a : R) :
    nativeOrdinaryLinePolynomialRead R (C a) = MvPolynomial.C a := by
  simp only [nativeOrdinaryLinePolynomialRead, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]

theorem nativeOrdinaryLinePolynomialRead_X :
    nativeOrdinaryLinePolynomialRead R X = lineX R := by
  simp only [nativeOrdinaryLinePolynomialRead, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

def nativeOrdinaryLineInverseRead : Polynomial R →+* NativeOrdinaryLineLaurent R :=
  Polynomial.eval₂RingHom ((algebraMap (Polynomial R) (NativeOrdinaryLineLaurent R)).comp C)
    (IsLocalization.Away.invSelf (X : Polynomial R))

private def nativeOrdinaryLineLaurentTarget : Polynomial R →+* LineCommonRing R :=
  (lineCommonRead R).comp (nativeOrdinaryLinePolynomialRead R)

private theorem nativeOrdinaryLineLaurentTarget_unit : IsUnit (nativeOrdinaryLineLaurentTarget R X) := by
  change IsUnit (lineCommonRead R (nativeOrdinaryLinePolynomialRead R X))
  rw [nativeOrdinaryLinePolynomialRead_X]
  exact IsLocalization.Away.algebraMap_isUnit (S := LineCommonRing R) (lineX R)

def nativeOrdinaryLineLaurentRead : NativeOrdinaryLineLaurent R →+* LineCommonRing R :=
  IsLocalization.Away.lift (g := nativeOrdinaryLineLaurentTarget R) X (nativeOrdinaryLineLaurentTarget_unit R)

theorem nativeOrdinaryLineLaurentRead_pos :
    (nativeOrdinaryLineLaurentRead R).comp (algebraMap (Polynomial R) (NativeOrdinaryLineLaurent R)) =
      (lineCommonRead R).comp (nativeOrdinaryLinePolynomialRead R) := by
  apply RingHom.ext
  intro a
  exact IsLocalization.Away.lift_eq (S := NativeOrdinaryLineLaurent R) (g := nativeOrdinaryLineLaurentTarget R)
    (X : Polynomial R) (nativeOrdinaryLineLaurentTarget_unit R) a

private theorem nativeOrdinaryLineLaurentRead_inv :
    nativeOrdinaryLineLaurentRead R (IsLocalization.Away.invSelf (X : Polynomial R)) = lineCommonInv R := by
  have h := congrArg (nativeOrdinaryLineLaurentRead R)
    (IsLocalization.Away.mul_invSelf (S := NativeOrdinaryLineLaurent R) (X : Polynomial R))
  rw [map_mul, map_one] at h
  have hX := DFunLike.congr_fun (nativeOrdinaryLineLaurentRead_pos R) (X : Polynomial R)
  change nativeOrdinaryLineLaurentRead R (algebraMap (Polynomial R) (NativeOrdinaryLineLaurent R) X) =
    lineCommonRead R (nativeOrdinaryLinePolynomialRead R X) at hX
  rw [nativeOrdinaryLinePolynomialRead_X] at hX
  rw [hX] at h
  exact (IsLocalization.Away.algebraMap_isUnit (S := LineCommonRing R) (lineX R)).mul_left_cancel
    (h.trans (lineCommon_mul_inv R).symm)

theorem nativeOrdinaryLineLaurentRead_neg :
    (nativeOrdinaryLineLaurentRead R).comp (nativeOrdinaryLineInverseRead R) =
      (lineOtherRead R).comp (nativeOrdinaryLinePolynomialRead R) := by
  apply Polynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, nativeOrdinaryLineInverseRead, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_C, nativeOrdinaryLinePolynomialRead_C, lineOtherRead_scalar]
    have h := DFunLike.congr_fun (nativeOrdinaryLineLaurentRead_pos R) (C a)
    change nativeOrdinaryLineLaurentRead R (algebraMap (Polynomial R) (NativeOrdinaryLineLaurent R) (C a)) =
      lineCommonRead R (nativeOrdinaryLinePolynomialRead R (C a)) at h
    rwa [nativeOrdinaryLinePolynomialRead_C] at h
  · simp only [RingHom.comp_apply, nativeOrdinaryLineInverseRead, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_X, nativeOrdinaryLineLaurentRead_inv, nativeOrdinaryLinePolynomialRead_X, lineOtherRead_x]

#print axioms nativeOrdinaryLinePolynomialRead_C
#print axioms nativeOrdinaryLinePolynomialRead_X
#print axioms nativeOrdinaryLineLaurentRead_pos
#print axioms nativeOrdinaryLineLaurentRead_neg
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
end
