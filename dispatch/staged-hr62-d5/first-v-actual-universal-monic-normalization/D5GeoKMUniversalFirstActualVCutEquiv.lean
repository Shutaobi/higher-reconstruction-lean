import D5GeoKMUniversalFirstActualVCutBackward

/-! The original v=1 chart incidence cut equals the literal existing
OldVChart ring. Both directions preserve the original root marking,
B and the corrected X',Y'; no closure/base-change premise is added. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal
universe u
variable (K : Type u) [Field K] [CharZero K]

private theorem firstVCutToChart_coeff (b : OldUBase K) :
    firstVProductCutToChart K (firstVCutCoeff K b) = firstVBaseToOldV K b := by
  change firstVProductCutToChart K (firstVProductCutRead K (MvPolynomial.C b)) = _
  rw [firstVProductCutToChart_read, firstVRawToOldV_C]

private theorem firstVCutToChart_B :
    firstVProductCutToChart K (firstVCutB K) = originalOldVB K := by
  change firstVProductCutToChart K (firstVProductCutRead K (firstUProdB K)) = _
  rw [firstVProductCutToChart_read, firstVRawToOldV_B]

private theorem firstVBase_read_scalar (a : K) :
    firstVBaseToOldV K (MvPolynomial.C a) = oldVCoeff K (MvPolynomial.C a) :=
  MvPolynomial.eval₂Hom_C _ _ _

private theorem firstVCutCartan_roundtrip :
    (firstVProductCutToChart K).comp (firstVCutCartanRead K) = oldVCoeff K := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change firstVProductCutToChart K (firstVCutCartanRead K (MvPolynomial.C a)) =
      oldVCoeff K (MvPolynomial.C a)
    rw [firstVCutCartanRead_C, firstVCutToChart_coeff, firstVBase_read_scalar]
  · intro j
    cases j with
    | none =>
      change firstVProductCutToChart K (firstVCutCartanRead K (MvPolynomial.X none)) = originalOldVU K
      rw [firstVCutCartanRead_U, firstVCutToChart_coeff, firstVBase_read_U]
    | some k =>
      change firstVProductCutToChart K (firstVCutCartanRead K (MvPolynomial.X (some k))) =
        oldVCoeff K (MvPolynomial.X (some k))
      rw [firstVCutCartanRead_root, firstVCutToChart_coeff, firstVBase_read_root]

private theorem firstVCutToChart_XPrime :
    firstVProductCutToChart K (firstVCutXPrime K) = oldVX K := by
  rw [firstVCutXPrime, map_add, map_mul, map_ofNat, firstVCutToChart_B,
    firstVCutToChart_coeff, firstVBase_read_G, originalOldVB, sub_add_cancel]

private theorem firstVCutToChart_YPrime :
    firstVProductCutToChart K (firstVCutYPrime K) = oldVY K := by
  rw [firstVCutYPrime, firstVCutToChart_coeff, firstVBase_read_Y]

theorem firstVCutToChart_roundtrip :
    (firstVProductCutToChart K).comp (oldVChartToFirstVCut K) = RingHom.id (OldVChart K) := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro a
    change firstVProductCutToChart K (oldVChartToFirstVCut K (oldVCoeff K a)) = oldVCoeff K a
    rw [oldVChartToFirstVCut_C]
    exact DFunLike.congr_fun (firstVCutCartan_roundtrip K) a
  · intro j
    cases j
    · change firstVProductCutToChart K (oldVChartToFirstVCut K (oldVX K)) = oldVX K
      rw [oldVChartToFirstVCut_X, firstVCutToChart_XPrime]
    · change firstVProductCutToChart K (oldVChartToFirstVCut K (oldVY K)) = oldVY K
      rw [oldVChartToFirstVCut_Y, firstVCutToChart_YPrime]

private theorem firstVBase_to_cut_roundtrip :
    (oldVChartToFirstVCut K).comp (firstVBaseToOldV K) = firstVCutCoeff K := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change oldVChartToFirstVCut K (firstVBaseToOldV K (MvPolynomial.C a)) =
      firstVCutCoeff K (MvPolynomial.C a)
    rw [firstVBase_read_scalar, oldVChartToFirstVCut_C, firstVCutCartanRead_C]
  · intro j
    cases j with
    | v =>
      change oldVChartToFirstVCut K (firstVBaseToOldV K (oldUV K)) = firstVCutCoeff K (oldUV K)
      rw [firstVBase_read_U, originalOldVU, oldVChartToFirstVCut_C, firstVCutCartanRead_U]
    | z =>
      change oldVChartToFirstVCut K (firstVBaseToOldV K (oldUZ K)) = firstVCutCoeff K (oldUZ K)
      rw [firstVBase_read_Z, originalOldVZ, map_sub, map_pow, oldVChartToFirstVCut_Y,
        originalOldVU, oldVChartToFirstVCut_C, firstVCutCartanRead_U, firstVCutYPrime, map_add,
        map_pow, add_sub_cancel_right]
    | root j =>
      change oldVChartToFirstVCut K (firstVBaseToOldV K (oldURoot K j)) = firstVCutCoeff K (oldURoot K j)
      rw [firstVBase_read_root, oldVChartToFirstVCut_C, firstVCutCartanRead_root]

private theorem roundtrip_V_coeff (a : OldUBase K) :
    oldVChartToFirstVCut K (firstVBaseToOldV K a) = firstVCutCoeff K a :=
  DFunLike.congr_fun (firstVBase_to_cut_roundtrip K) a

private theorem roundtrip_V_B : oldVChartToFirstVCut K (originalOldVB K) = firstVCutB K := by
  have hg : oldVChartToFirstVCut K (originalOldVG K) = firstVCutCoeff K (firstVParamG K) := by
    rw [← firstVBase_read_G]
    exact roundtrip_V_coeff K (firstVParamG K)
  rw [originalOldVB, map_sub, map_mul, map_ofNat, oldVChartToFirstVCut_X, hg,
    firstVCutXPrime, add_sub_cancel_right]

theorem oldVChartToCut_roundtrip :
    (oldVChartToFirstVCut K).comp (firstVProductCutToChart K) = RingHom.id (FirstVProductCut K) := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro b
    change oldVChartToFirstVCut K
      (firstVProductCutToChart K (firstVProductCutRead K (MvPolynomial.C b))) = firstVCutCoeff K b
    rw [firstVProductCutToChart_read, firstVRawToOldV_C, roundtrip_V_coeff]
  · intro j
    cases j
    · change oldVChartToFirstVCut K (firstVProductCutToChart K (firstVProductCutRead K (firstUProdX K))) =
        firstVProductCutRead K (firstUProdX K)
      rw [firstVProductCutToChart_read, firstVRawToOldV_X, map_add, map_mul,
        originalOldVU, oldVChartToFirstVCut_C, firstVCutCartanRead_U, roundtrip_V_B,
        roundtrip_V_coeff, ← firstVCut_X_read]
    · change oldVChartToFirstVCut K (firstVProductCutToChart K (firstVProductCutRead K (firstUProdY K))) =
        firstVProductCutRead K (firstUProdY K)
      rw [firstVProductCutToChart_read, firstVRawToOldV_Y, map_add, roundtrip_V_B, roundtrip_V_coeff,
        ← firstVCut_Y_read]

def actualFirstVCutEquiv : FirstVProductCut K ≃+* OldVChart K :=
  RingEquiv.ofRingHom (firstVProductCutToChart K) (oldVChartToFirstVCut K)
    (firstVCutToChart_roundtrip K) (oldVChartToCut_roundtrip K)

theorem actualFirstVCutEquiv_B : actualFirstVCutEquiv K (firstVCutB K) = originalOldVB K :=
  firstVCutToChart_B K

#print axioms firstVCutToChart_roundtrip
#print axioms oldVChartToCut_roundtrip
#print axioms actualFirstVCutEquiv
#print axioms actualFirstVCutEquiv_B

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
