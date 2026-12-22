import D5GeoKMUniversalFirstFullWireOverlapEquiv
import D5GeoKMUniversalFirstActualVCutEquiv
import D5GeoKMUniversalFirstActualVWholeBOpen

/-! Regularity of original A on the entire D(V) part of the first u
wire cut. On the true reciprocal whole v chart A=U B, where only U is
inverted and B is already regular on the whole v cut. No stronger
claim about either completed ring, and no P_v inversion, is used. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal
universe u
variable (K : Type u) [Field K]

private theorem wholeFirstAway_mul_left_injective {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] (t b : R) [IsLocalization.Away t S] (hB : Function.Injective (fun r : R => b * r)) :
    Function.Injective (fun z : S => algebraMap R S b * z) := by
  let g := algebraMap R S
  intro x y h
  apply sub_eq_zero.mp
  let w := x - y
  have hw : g b * w = 0 := by
    have hxy : g b * x = g b * y := h
    change g b * (x - y) = 0
    exact (mul_sub (g b) x y).trans (sub_eq_zero.mpr hxy)
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (S := S) t w
  have ha0 : g (b * a) = 0 := by
    have he : w * g t ^ n = g a := ha
    calc
      _ = g b * g a := g.map_mul b a
      _ = g b * (w * g t ^ n) := congrArg (fun q => g b * q) he.symm
      _ = (g b * w) * g t ^ n := (mul_assoc _ _ _).symm
      _ = 0 := by rw [hw, zero_mul]
  obtain ⟨m, hm⟩ := IsLocalization.Away.exists_of_eq (S := S) t
    (ha0.trans g.map_zero.symm)
  have hba : b * (t ^ m * a) = b * 0 := by
    calc
      _ = t ^ m * (b * a) := by ac_rfl
      _ = t ^ m * 0 := hm
      _ = _ := by rw [mul_zero, mul_zero]
  have hta : t ^ m * a = 0 := hB hba
  have ht : IsUnit (g t) := IsLocalization.Away.algebraMap_isUnit (S := S) t
  have hga : g a = 0 := (ht.pow m).mul_left_cancel (by
    have hh := congrArg g hta
    rw [map_mul, map_pow, map_zero] at hh
    exact hh.trans (mul_zero _).symm)
  change w = 0
  exact (ht.pow n).mul_right_cancel (ha.trans (hga.trans (zero_mul _).symm))

theorem fullFirstUToV_A :
    fullFirstUToV K (fullFirstURawRead K (firstUProdA K)) =
      fullFirstVRawRead K (firstUProdA K) :=
  (fullFirstUToV_raw K _).trans (firstFullWireFlipRaw_A K _ _)

private theorem fullFirstV_A_eq_ratio_times_B :
    fullFirstVRawRead K (firstUProdA K) =
      fullFirstVRawRead K (firstFullWireRatio K) * fullFirstVRawRead K (firstUProdB K) := by
  change fullFirstVRead K (firstVProductCutRead K (firstUProdA K)) =
    fullFirstVRead K (firstVCutCoeff K (oldUV K)) * fullFirstVRead K (firstVCutB K)
  rw [firstVCut_A_read, map_mul]

variable [CharZero K]

private theorem fullFirstV_B_regular :
    Function.Injective (fun z : FullFirstVReciprocal K => fullFirstVRawRead K (firstUProdB K) * z) := by
  letI : IsDomain (OldVChart K) := actual_universal_oldV_domain K
  letI : IsDomain (FirstVProductCut K) := (actualFirstVCutEquiv K).toMulEquiv.isDomain (OldVChart K)
  have hb : firstVCutB K ≠ 0 := by
    intro hz
    apply originalWholeOldV_B_ne_zero K
    rw [← actualFirstVCutEquiv_B, hz, map_zero]
  exact wholeFirstAway_mul_left_injective (R := FirstVProductCut K) (S := FullFirstVReciprocal K)
    (fullFirstVRatio K) (firstVCutB K) (fun _ _ hab => mul_left_cancel₀ hb hab)

private theorem fullFirstV_A_regular :
    Function.Injective (fun z : FullFirstVReciprocal K => fullFirstVRawRead K (firstUProdA K) * z) := by
  intro x y hxy
  apply fullFirstV_B_regular K
  have hU : IsUnit (fullFirstVRawRead K (firstFullWireRatio K)) :=
    isUnit_of_mul_eq_one _ _ (fullFirstV_mul_inverse K)
  apply hU.mul_left_cancel
  simp only [fullFirstV_A_eq_ratio_times_B, mul_assoc] at hxy
  exact hxy

theorem fullFirstU_A_regular :
    Function.Injective (fun z : FullFirstUReciprocal K => fullFirstURawRead K (firstUProdA K) * z) := by
  intro x y hxy
  apply (actualFirstFullWireOverlapEquiv K).injective
  apply fullFirstV_A_regular K
  have h := congrArg (fullFirstUToV K) hxy
  simpa only [map_mul, fullFirstUToV_A] using h

#print axioms fullFirstUToV_A
#print axioms fullFirstU_A_regular

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
