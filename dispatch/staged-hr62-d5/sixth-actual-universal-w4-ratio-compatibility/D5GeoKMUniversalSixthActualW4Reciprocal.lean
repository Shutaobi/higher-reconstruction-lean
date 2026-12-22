import D5GeoKMUniversalSixthActualW4OriginalPairs

/-! Original W₄ projective ratios and the sixth regular ratios agree
as projective points on the true common universal overlap. In the two
chosen affine frames their four values multiply exactly to one. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal
universe u
variable (K : Type u) [Field K] [CharZero K]

def universalSixthOldPairScale (j : Fin 4) : OldUPrincipalV K :=
  universalSixthVReciprocal K ^ (if j.val = 3 then 2 else (universalSixthTailIndices j).card)

private theorem universalSixthTail_card (j : Fin 4) :
    (universalSixthTailIndices j).card = 4 - j.val := by
  fin_cases j <;> decide

private theorem actualUniversalSixth_oldNumerator_scale (j : Fin 4) :
    universalOldVDenseToSixth K (universalSixthOldWNumerator K j) =
      universalSixthOldPairScale K j * universalSixthBaseRead K (universalSixthGraphNumerator K j) := by
  let v₀ := universalSixthBaseRead K (oldUV K)
  let u₀ := universalSixthVReciprocal K
  let h₀ := universalSixthBaseRead K (oldUH K)
  have hvu : v₀ * u₀ = 1 := universalSixth_V_mul_reciprocal K
  by_cases hj : j.val = 3
  · rw [universalSixthOldWNumerator, if_pos hj, universalOldVDenseToSixth_Cartan,
      universalOldVCartanToSixth_ell, universalSixthOldPairScale, if_pos hj,
      universalSixthGraphNumerator, if_pos hj, map_mul]
    let l := universalSixthBaseRead K (oldULambda K 4)
    change u₀ * l = u₀ ^ 2 * (v₀ * l)
    calc
      _ = (v₀ * u₀) * (u₀ * l) := by rw [hvu, one_mul]
      _ = _ := by ring
  · rw [universalSixthOldWNumerator, if_neg hj, universalOldVDenseToSixth_Y, universalOldVYOnSixth,
      universalSixthOldPairScale, if_neg hj, universalSixthGraphNumerator, if_neg hj,
      map_mul, map_pow, universalSixthTail_card]
    change h₀ * u₀ ^ 2 = u₀ ^ (4 - j.val) * (v₀ ^ (2 - j.val) * h₀)
    have he : 4 - j.val = (2 - j.val) + 2 := by
      have hlt := j.isLt
      omega
    calc
      _ = (v₀ * u₀) ^ (2 - j.val) * (h₀ * u₀ ^ 2) := by rw [hvu, one_pow, one_mul]
      _ = _ := by
        rw [he, pow_add, mul_pow]
        ac_rfl

private theorem actualUniversalSixth_oldDenominator_scale (j : Fin 4) :
    universalOldVDenseToSixth K (universalSixthOldWDenominator K j) =
      universalSixthOldPairScale K j * universalSixthBaseRead K (universalSixthGraphDenominator K j) := by
  by_cases hj : j.val = 3
  · rw [universalSixthOldWDenominator, if_pos hj, universalOldVDenseToSixth_Y, universalOldVYOnSixth,
      universalSixthOldPairScale, if_pos hj, universalSixthGraphDenominator, if_pos hj]
    exact mul_comm _ _
  · rw [universalSixthOldWDenominator, if_neg hj, universalOldVDenseToSixth_WTail,
      universalSixthOldPairScale, if_neg hj, universalSixthGraphDenominator, if_neg hj]

theorem actualUniversalSixth_W4_ratio_reciprocal (j : Fin 4) :
    universalOldVDenseToSixth K (w4DenseGammaVar K (universalSixthW4Slot j)) *
      oldUPrincipalVRead K (universalSixthGraphRatio K j) = 1 := by
  let f := universalOldVDenseToSixth K
  let ρ := oldUPrincipalVRead K
  let β := f (w4DenseGammaVar K (universalSixthW4Slot j))
  let γ := ρ (universalSixthGraphRatio K j)
  let d := universalSixthBaseRead K (universalSixthGraphDenominator K j)
  let n := universalSixthBaseRead K (universalSixthGraphNumerator K j)
  let s := universalSixthOldPairScale K j
  have hγ : γ * d = n := by
    have h := congrArg ρ (universalSixthGraphRatio_mul_denominator K j)
    simpa only [map_mul] using h
  have hβ : β * (s * n) = s * d := by
    have h := congrArg f (exactW4_slot_mul_sixth_original_numerator K j)
    simp only [map_mul, actualUniversalSixth_oldNumerator_scale, actualUniversalSixth_oldDenominator_scale] at h
    exact h
  have hd : IsUnit d := IsUnit.map ρ (universalSixthGraphDenominator_isUnit K j)
  have hs : IsUnit s := (universalSixthCommon_unit_U K).pow _
  change β * γ = 1
  apply (hs.mul hd).mul_right_cancel
  calc
    _ = β * (s * (γ * d)) := by ac_rfl
    _ = s * d := by rw [hγ, hβ]
    _ = _ := by rw [one_mul]

#print axioms actualUniversalSixth_W4_ratio_reciprocal

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
