import D5GeoKMUniversalSixthActualReciprocalMaps

/-! Both reciprocal composites preserve the original parameters and
the original affine generators. The only cancellations are of V and U
on the genuine common principal opens. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal
universe u
variable (K : Type u) [Field K]

private theorem exactOldUBaseToVDenseU_scalar (a : K) :
    exactOldUBaseToVDenseU K (MvPolynomial.C a) = exactOldVDenseUCartan K (MvPolynomial.C a) :=
  MvPolynomial.eval₂Hom_C _ _ _

private theorem universalOldVCartanToSixth_scalar (a : K) :
    universalOldVCartanToSixth K (MvPolynomial.C a) = universalSixthBaseRead K (MvPolynomial.C a) :=
  MvPolynomial.eval₂Hom_C _ _ _

theorem oldCommonCartan_roundtrip :
    (exactSixthVToOldVDenseU K).comp (universalOldVCartanToSixth K) = exactOldVDenseUCartan K := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change exactSixthVToOldVDenseU K (universalOldVCartanToSixth K (MvPolynomial.C a)) = _
    rw [universalOldVCartanToSixth_scalar, exactSixthVToOldVDenseU_base, exactOldUBaseToVDenseU_scalar]
  · intro j
    cases j with
    | none =>
      change exactSixthVToOldVDenseU K (universalOldVCartanToSixth K (MvPolynomial.X none)) =
        exactOldVDenseU_U K
      rw [universalOldVCartanToSixth_U, exactSixthVToOldVDenseU_reciprocal]
    | some j =>
      change exactSixthVToOldVDenseU K (universalOldVCartanToSixth K (MvPolynomial.X (some j))) =
        exactOldVDenseUCartan K (MvPolynomial.X (some j))
      rw [universalOldVCartanToSixth_root, exactSixthVToOldVDenseU_base, exactOldUBaseToVDenseU_root]

private theorem newCommonBase_roundtrip_Z :
    exactOldVDenseUToSixthV K (exactOldUBaseToVDenseU K (oldUZ K)) =
      universalSixthBaseRead K (oldUZ K) := by
  rw [exactOldUBaseToVDenseU_Z, exactOldVDenseU_Z, map_sub, map_pow, exactOldVDenseUToSixthV_Y,
    exactOldVDenseUToSixthV_U, universalOldVYOnSixth, oldUH, map_add, map_one, map_mul, map_pow]
  let v₀ := universalSixthBaseRead K (oldUV K)
  let z₀ := universalSixthBaseRead K (oldUZ K)
  let u₀ := universalSixthVReciprocal K
  change (1 + v₀ ^ 2 * z₀) * u₀ ^ 2 - u₀ ^ 2 = z₀
  have hVU : v₀ * u₀ = 1 := universalSixth_V_mul_reciprocal K
  calc
    _ = (v₀ * u₀) ^ 2 * z₀ := by ring
    _ = _ := by rw [hVU, one_pow, one_mul]

theorem newCommonBase_roundtrip :
    (exactOldVDenseUToSixthV K).comp (exactOldUBaseToVDenseU K) = universalSixthBaseRead K := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change exactOldVDenseUToSixthV K (exactOldUBaseToVDenseU K (MvPolynomial.C a)) = _
    rw [exactOldUBaseToVDenseU_scalar, exactOldVDenseUToSixthV_Cartan, universalOldVCartanToSixth_scalar]
  · intro j
    cases j with
    | v =>
      change exactOldVDenseUToSixthV K (exactOldUBaseToVDenseU K (oldUV K)) =
        universalSixthBaseRead K (oldUV K)
      rw [exactOldUBaseToVDenseU_V, exactOldVDenseUToSixthV_V]
    | z =>
      exact newCommonBase_roundtrip_Z K
    | root j =>
      change exactOldVDenseUToSixthV K (exactOldUBaseToVDenseU K (oldURoot K j)) =
        universalSixthBaseRead K (oldURoot K j)
      rw [exactOldUBaseToVDenseU_root, exactOldVDenseUToSixthV_Cartan, universalOldVCartanToSixth_root]

theorem exactSixthV_oldY_readback :
    exactSixthVToOldVDenseU K (universalOldVYOnSixth K) = exactOldVDenseU_Y K := by
  rw [universalOldVYOnSixth, map_mul, map_pow, exactSixthVToOldVDenseU_base,
    exactOldUBaseToVDenseU_H, exactSixthVToOldVDenseU_reciprocal]
  let v₀ := exactOldVDenseU_V K
  let y₀ := exactOldVDenseU_Y K
  let u₀ := exactOldVDenseU_U K
  change y₀ * v₀ ^ 2 * u₀ ^ 2 = y₀
  have hUV : u₀ * v₀ = 1 := exactOldVDenseU_UV K
  calc
    _ = y₀ * (u₀ * v₀) ^ 2 := by ring
    _ = _ := by rw [hUV, one_pow, mul_one]

private theorem exactSixthV_oldX_cleared_readback :
    exactSixthVToOldVDenseU K (universalSixthChartRead K (oldU_XCleared K)) =
      exactOldVDenseU_V K ^ 3 * exactOldVDenseU_X K := by
  rw [exactSixthVToOldVDenseU_chart, oldU_XCleared]
  simp only [map_add, map_mul, map_pow, map_ofNat, exactOldUToVDenseU_C, exactOldUToVDenseU_A,
    exactOldUBaseToVDenseU_V, exactOldUBaseToVDenseU_GCleared]
  let u₀ := exactOldVDenseU_U K
  let v₀ := exactOldVDenseU_V K
  let x₀ := exactOldVDenseU_X K
  let g₀ := exactOldVDenseU_G K
  change v₀ ^ 4 * (u₀ * (x₀ - 2 * g₀)) + 2 * (v₀ ^ 3 * g₀) = v₀ ^ 3 * x₀
  have hUV : u₀ * v₀ = 1 := exactOldVDenseU_UV K
  calc
    _ = v₀ ^ 3 * ((u₀ * v₀) * (x₀ - 2 * g₀)) + 2 * (v₀ ^ 3 * g₀) := by ring
    _ = _ := by
      rw [hUV, one_mul]
      ring

theorem exactSixthV_oldX_readback :
    exactSixthVToOldVDenseU K (universalOldVXOnSixth K) = exactOldVDenseU_X K := by
  rw [universalOldVXOnSixth, map_mul, map_pow, exactSixthV_oldX_cleared_readback,
    exactSixthVToOldVDenseU_reciprocal]
  let v₀ := exactOldVDenseU_V K
  let x₀ := exactOldVDenseU_X K
  let u₀ := exactOldVDenseU_U K
  change v₀ ^ 3 * x₀ * u₀ ^ 3 = x₀
  have hUV : u₀ * v₀ = 1 := exactOldVDenseU_UV K
  calc
    _ = (u₀ * v₀) ^ 3 * x₀ := by ring
    _ = _ := by rw [hUV, one_pow, one_mul]

variable [CharZero K]

theorem newCommon_A_roundtrip :
    exactOldVDenseUToSixthV K (exactSixthVToOldVDenseU K (universalSixthChartRead K (oldUA K))) =
      universalSixthChartRead K (oldUA K) := by
  let f := (exactOldVDenseUToSixthV K).comp (exactSixthVToOldVDenseU K)
  let a := universalSixthChartRead K (oldUA K)
  let h := universalSixthBaseRead K (oldUH K)
  let d := universalSixthBaseRead K (2 * (oldUP K + oldUV K * oldUQ K))
  have hc (z : OldUBase K) : f (universalSixthBaseRead K z) = universalSixthBaseRead K z := by
    change exactOldVDenseUToSixthV K (exactSixthVToOldVDenseU K (universalSixthBaseRead K z)) = _
    rw [exactSixthVToOldVDenseU_base]
    exact DFunLike.congr_fun (newCommonBase_roundtrip K) z
  have ha : a * h + d = 0 := by
    let q := universalSixthChartRead K
    let c := oldUCoeff K (oldUH K)
    let e := oldUCoeff K (2 * (oldUP K + oldUV K * oldUQ K))
    change q (oldUA K) * q c + q e = 0
    calc
      _ = q (oldUA K * c + e) := by rw [q.map_add, q.map_mul]
      _ = 0 := by
        change q (oldUA K * oldUCoeff K (oldUH K) +
          oldUCoeff K (2 * (oldUP K + oldUV K * oldUQ K))) = 0
        rw [actual_oldU_rel K, map_zero]
  have hf : f a * h + d = 0 := by
    have ht := congrArg f ha
    simp only [map_add, map_mul, map_zero, show f h = h from hc (oldUH K),
      show f d = d from hc (2 * (oldUP K + oldUV K * oldUQ K))] at ht
    exact ht
  have hU : IsUnit h :=
    IsUnit.map (oldUPrincipalVRead K) (actual_oldU_H_unit_on_universal_Pu K)
  exact hU.mul_right_cancel (add_right_cancel (hf.trans ha.symm))

#print axioms oldCommonCartan_roundtrip
#print axioms newCommonBase_roundtrip
#print axioms exactSixthV_oldY_readback
#print axioms exactSixthV_oldX_readback
#print axioms newCommon_A_roundtrip

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
