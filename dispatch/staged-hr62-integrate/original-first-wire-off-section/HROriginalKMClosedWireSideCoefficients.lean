import HROriginalKMClosedWireOriginScalar
import HROriginalKMSideZeroPolynomialPushout
import D5GeoKMOriginalFirstUWireSide

/-! Both literal first wire sides have zero defining coefficients at
this same completed closed point. The root labels and all three raw
coordinate maps are those checked in ClosedWireOriginScalar. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedWireOrigin
open HROriginalWireBase HROriginalFirstVWireSide HROriginalFirstUWireSide WireSideBaseChange
open scoped BigOperators
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

private def closedWireRawRead : Raw K →+* K :=
  (originalWireClosedScalar K c i hi).comp (Ideal.Quotient.mk (EquationIdeal K))

private def closedWireCoeffRead : Coeff K →+* K :=
  (closedWireRawRead K c i hi).comp MvPolynomial.C

private theorem closedWireCoeff_root (j : Fin 5) :
    closedWireCoeffRead K c i hi (root K j) = 0 :=
  originalWireClosedScalar_mark K c i hi (.inr (some j))

private theorem closedWireCoeff_z : closedWireCoeffRead K c i hi (z K) = 0 :=
  originalWireClosedScalar_mark K c i hi (.inr none)

private theorem closedWireCoeff_sigma (n : ℕ) (hn : 0 < n) :
    closedWireCoeffRead K c i hi (sigma K n) = 0 := by
  rw [sigma, map_sum]
  apply Finset.sum_eq_zero
  intro J hJ
  rw [map_prod]
  have hc : J.card = n := (Finset.mem_powersetCard.mp hJ).2
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (hc.symm ▸ hn)
  exact Finset.prod_eq_zero hj (closedWireCoeff_root K c i hi j)

private theorem closedWireCoeff_p : closedWireCoeffRead K c i hi (p K) = 0 := by
  simp only [p, map_add, map_sub, map_mul, map_pow, closedWireCoeff_z, zero_pow (by decide : 2 ≠ 0),
    mul_zero, sub_zero, closedWireCoeff_sigma K c i hi 4 (by decide), add_zero]

private theorem closedWireCoeff_s : closedWireCoeffRead K c i hi (s K) = 0 := by
  simp only [s, map_sub, map_mul, closedWireCoeff_z, mul_zero,
    closedWireCoeff_sigma K c i hi 3 (by decide), sub_zero]

private theorem closedWireRaw_C (a : Coeff K) :
    closedWireRawRead K c i hi (MvPolynomial.C a) = closedWireCoeffRead K c i hi a := rfl

private theorem closedWireRaw_X : closedWireRawRead K c i hi (x K) = 0 :=
  originalWireClosedScalar_mark K c i hi (.inl false)

private theorem closedWireRaw_Y : closedWireRawRead K c i hi (y K) = 0 :=
  originalWireClosedScalar_mark K c i hi (.inl true)

theorem closedVSide_coefficients :
    SideCoefficientsZero (originalVWireSide K) (originalWireClosedScalar K c i hi) := by
  constructor
  · change closedWireRawRead K c i hi (rawA K) = _
    simp only [rawA, map_sub, closedWireRaw_X, closedWireRaw_C, closedWireCoeff_p, sub_zero]
  · change closedWireRawRead K c i hi (rawB K) = _
    simp only [rawB, map_sub, closedWireRaw_Y, closedWireRaw_C, closedWireCoeff_s, sub_zero]
  · change closedWireRawRead K c i hi (rawC K) = _
    simp only [rawC, map_add, closedWireRaw_X, closedWireRaw_C, closedWireCoeff_p, add_zero]
  · change closedWireRawRead K c i hi (rawD K) = _
    simp only [rawD, map_add, map_mul, closedWireRaw_C, closedWireCoeff_z, zero_mul,
      closedWireCoeff_sigma K c i hi 5 (by decide), mul_zero, add_zero]

theorem closedUSide_coefficients :
    SideCoefficientsZero (originalUWireSide K) (originalWireClosedScalar K c i hi) := by
  let h := closedVSide_coefficients K c i hi
  exact ⟨h.b, h.a, h.e, h.c⟩

#print axioms closedVSide_coefficients
#print axioms closedUSide_coefficients
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedWireOrigin
