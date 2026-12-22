import D5ActualKMSpinPlusWallParameter
import D5GeoKMUniversalResidualRatioValues

/-! An actual affine map into the original r=2 V pivot over the
plus-spin wall: v=z, p=z+b₂, q=1. This asserts neither contraction
constancy nor a second chart at infinity. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal UniversalResidual
universe u
variable (K : Type u) [Field K]

def actualKMSpinPlusWallPivotVariable : Bool → Polynomial (ActualKMSpinPlusWallBase K)
  | false => actualKMSpinPlusWallCoeff K (ell K 2)
  | true => 1

def actualKMSpinPlusWallPivotRaw : PivotPoly K →+* Polynomial (ActualKMSpinPlusWallBase K) :=
  MvPolynomial.eval₂Hom (actualKMSpinPlusWallCoeff K) (actualKMSpinPlusWallPivotVariable K)

private theorem actualKMSpinPlusWallPivotRaw_C (a : W4Universal.Cartan K) :
    actualKMSpinPlusWallPivotRaw K (MvPolynomial.C a) = actualKMSpinPlusWallCoeff K a := by
  simp only [actualKMSpinPlusWallPivotRaw, MvPolynomial.eval₂Hom_C]

private theorem actualKMSpinPlusWallPivotRaw_X (a : Bool) :
    actualKMSpinPlusWallPivotRaw K (MvPolynomial.X a) = actualKMSpinPlusWallPivotVariable K a := by
  simp only [actualKMSpinPlusWallPivotRaw, MvPolynomial.eval₂Hom_X']

private theorem actualKMSpinPlusWallPivotRaw_kills : pivotAtIdeal K 2 ≤ RingHom.ker (actualKMSpinPlusWallPivotRaw K) := by
  apply Ideal.span_le.mpr
  intro z hz
  have h : z = MvPolynomial.X false * MvPolynomial.X true - MvPolynomial.C (ell K 2) :=
    Set.mem_singleton_iff.mp hz
  subst z
  apply RingHom.mem_ker.mpr
  rw [map_sub, map_mul, actualKMSpinPlusWallPivotRaw_X K false, actualKMSpinPlusWallPivotRaw_X K true,
    actualKMSpinPlusWallPivotRaw_C]
  change actualKMSpinPlusWallCoeff K (ell K 2) * 1 - actualKMSpinPlusWallCoeff K (ell K 2) = 0
  rw [mul_one, sub_self]

def actualKMSpinPlusWallPivotRead : EAt K 2 →+* Polynomial (ActualKMSpinPlusWallBase K) :=
  Ideal.Quotient.lift (pivotAtIdeal K 2) (actualKMSpinPlusWallPivotRaw K)
    (fun _ hz => RingHom.mem_ker.mp (actualKMSpinPlusWallPivotRaw_kills K hz))

theorem actualKMSpinPlusWallPivotRead_coeff (a : W4Universal.Cartan K) :
    actualKMSpinPlusWallPivotRead K (eAtCoeff K 2 a) = actualKMSpinPlusWallCoeff K a := by
  simpa only [actualKMSpinPlusWallPivotRead, eAtCoeff, RingHom.comp_apply, eAtMk, Ideal.Quotient.lift_mk] using
    actualKMSpinPlusWallPivotRaw_C K a

theorem actualKMSpinPlusWallPivotRead_p :
    actualKMSpinPlusWallPivotRead K (pAt K 2) = actualKMSpinPlusWallCoeff K (ell K 2) := by
  simpa only [actualKMSpinPlusWallPivotRead, pAt, eAtMk, Ideal.Quotient.lift_mk, actualKMSpinPlusWallPivotVariable] using
    actualKMSpinPlusWallPivotRaw_X K false

theorem actualKMSpinPlusWallPivotRead_q :
    actualKMSpinPlusWallPivotRead K (qAt K 2) = 1 := by
  simpa only [actualKMSpinPlusWallPivotRead, qAt, eAtMk, Ideal.Quotient.lift_mk, actualKMSpinPlusWallPivotVariable] using
    actualKMSpinPlusWallPivotRaw_X K true

#print axioms actualKMSpinPlusWallPivotRead_coeff
#print axioms actualKMSpinPlusWallPivotRead_p
#print axioms actualKMSpinPlusWallPivotRead_q
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
