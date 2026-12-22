import D5ActualKMSpinPlusWallOriginalVNormalForms

/-! Calculate B on the same original pre-exceptional V chart using
X′−2G, and then its genuine wire X̂, Ŷ and Z, not different analytic
coordinates. These are constant on the actual V-line. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal UniversalResidual Polynomial
universe u
variable (K : Type u) [Field K]

def actualKMSpinPlusWallOldVRead : OldVChart K →+* Polynomial (ActualKMSpinPlusWallBase K) :=
  (actualKMSpinPlusWallPivotRead K).comp (oldToResidual K 2)

theorem actualKMSpinPlusWallOldVRead_base (a : OldUBase K) :
    actualKMSpinPlusWallOldVRead K (firstVBaseToOldV K a) = actualKMSpinPlusWallVBaseRead K a :=
  congrArg (fun z : OldVChart K => actualKMSpinPlusWallOldVRead K z)
    (firstVOriginalNormalizedRead_C K a).symm

theorem actualKMSpinPlusWallOldVRead_XPrime :
    actualKMSpinPlusWallOldVRead K (oldVX K) = -(2 * actualKMSpinPlusHeadProduct K) := by
  have hx : actualKMSpinPlusWallOldVRead K (oldVX K) =
      actualKMSpinPlusWallPivotRead K (oldXAt K 2) :=
    congrArg (fun z : EAt K 2 => actualKMSpinPlusWallPivotRead K z) (oldToResidual_X K 2)
  rw [hx, actualKMSpinPlusWallPivot_oldX]
  simp only [actualKMSpinPlusWallCoeff_factor, actualKMSpinPlusHeadProduct, actualKMSpinPlusB]
  ring

theorem actualKMSpinPlusWallOldVRead_B :
    actualKMSpinPlusWallOldVRead K (originalOldVB K) = 0 := by
  have hg : actualKMSpinPlusWallOldVRead K (originalOldVG K) = -actualKMSpinPlusHeadProduct K :=
    (congrArg (fun z : OldVChart K => actualKMSpinPlusWallOldVRead K z) (firstVBase_read_G K).symm).trans
      ((actualKMSpinPlusWallOldVRead_base K (firstVParamG K)).trans (actualKMSpinPlusWallVBaseRead_G K))
  rw [originalOldVB, map_sub, map_mul, map_ofNat, actualKMSpinPlusWallOldVRead_XPrime, hg]
  ring

theorem actualKMSpinPlusWallOldVRead_WireX :
    actualKMSpinPlusWallOldVRead K (firstVRawToOldV K (firstUProdX K)) = 0 := by
  rw [firstVRawToOldV_X, map_add, map_mul, actualKMSpinPlusWallOldVRead_B, mul_zero, zero_add,
    actualKMSpinPlusWallOldVRead_base, actualKMSpinPlusWallVBaseRead_P]

theorem actualKMSpinPlusWallOldVRead_WireY :
    actualKMSpinPlusWallOldVRead K (firstVRawToOldV K (firstUProdY K)) =
      -C (actualKMSpinPlusB K 0 * actualKMSpinPlusB K 1 * actualKMSpinPlusB K 2) := by
  rw [firstVRawToOldV_Y, map_add, actualKMSpinPlusWallOldVRead_B, zero_add,
    actualKMSpinPlusWallOldVRead_base, actualKMSpinPlusWallVBaseRead_S]

theorem actualKMSpinPlusWallOldVRead_WireZ :
    actualKMSpinPlusWallOldVRead K (firstVRawToOldV K (MvPolynomial.C (oldUZ K))) =
      -C ((actualKMSpinPlusB K 3)^2) := by
  rw [firstVRawToOldV_C, actualKMSpinPlusWallOldVRead_base, actualKMSpinPlusWallVBaseRead_Z]

#print axioms actualKMSpinPlusWallOldVRead_base
#print axioms actualKMSpinPlusWallOldVRead_XPrime
#print axioms actualKMSpinPlusWallOldVRead_B
#print axioms actualKMSpinPlusWallOldVRead_WireX
#print axioms actualKMSpinPlusWallOldVRead_WireY
#print axioms actualKMSpinPlusWallOldVRead_WireZ
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
