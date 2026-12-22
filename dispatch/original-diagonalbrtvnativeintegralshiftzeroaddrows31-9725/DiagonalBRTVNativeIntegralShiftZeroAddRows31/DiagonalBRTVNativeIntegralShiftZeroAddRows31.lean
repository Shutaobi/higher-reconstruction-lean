import HigherReconstruction.DiagonalBRTVNativeChainConeShiftGrade31

/-! The actual integral signs and degree casts on one cochain give the
zero-shift and sum-shift differential comparisons. These are on the
original bounded complexes, not a chosen isomorphic replacement. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
universe u
variable {R : Type u} [CommRing R]

theorem actualNativeShiftAdd_sign31 (r s : ℤ) :
    degreeSign R s * degreeSign R r = degreeSign R (r+s) := by
  by_cases hr : r % 2 = 0
  · by_cases hs : s % 2 = 0
    · have h : (r+s) % 2 = 0 := by omega
      simp [degreeSign,hr,hs,h]
    · have h : (r+s) % 2 ≠ 0 := by omega
      simp [degreeSign,hr,hs,h]
  · by_cases hs : s % 2 = 0
    · have h : (r+s) % 2 ≠ 0 := by omega
      simp [degreeSign,hr,hs,h]
    · have h : (r+s) % 2 = 0 := by omega
      simp [degreeSign,hr,hs,h]

theorem actualNativeShiftAdd_index31 (i r s : ℤ) : (i+s)+r = i+(r+s) := by omega

theorem actualNativeShiftAdd_d31 (A : BoundedCoh R) (r s i : ℤ)
    (x : A.cochain.X ((i+s)+r)) :
    (nativeShift31 A (r+s)).cochain.d i (castComponent A (actualNativeShiftAdd_index31 i r s) x) =
      castComponent A (actualNativeShiftAdd_index31 (i+1) r s)
        ((nativeShift31 (nativeShift31 A r) s).cochain.d i x) := by
  rw [actualNativeConeShift_shift_d31 A (r+s) i,
    actualNativeConeShift_shift_d31 (nativeShift31 A r) s i,
    actualNativeConeShift_shift_d31 A r (i+s),
    nativeShift31_cast, castComponent_d]
  simpa only [map_smul, smul_smul, actualNativeShiftAdd_sign31, castComponent_trans]

theorem actualNativeShiftZero_d31 (A : BoundedCoh R) (i : ℤ) (x : A.cochain.X (i+0)) :
    A.cochain.d i (castComponent A (add_zero i) x) =
      castComponent A (add_zero (i+1)) ((nativeShift31 A 0).cochain.d i x) := by
  have hs : degreeSign R (0 : ℤ) = 1 := by simp [degreeSign]
  rw [actualNativeConeShift_shift_d31 A 0 i, castComponent_d]
  simpa only [hs, one_smul, castComponent_trans]

#print axioms actualNativeShiftAdd_sign31
#print axioms actualNativeShiftAdd_d31
#print axioms actualNativeShiftZero_d31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
