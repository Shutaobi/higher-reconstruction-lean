import D5GeoKMUniversalSixthActualGraphRatios
import D5GeoKMUniversalSixthActualReciprocalMaps
import D5GeoKMUniversalResidualRatioValues

/-! Directly compare the literal pairs [Y' : ∏_{k>j}(U+b_k)] with
the four ratios on the genuine sixth common open. This does not identify
one of the first five pivots as an intermediate graph. The actual two
coordinates of each pair are rescaled by the very same unit, not merely
compared after discarding the denominator. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open W4Universal UniversalResidual
open scoped BigOperators
universe u

private theorem actualSixthPair_tail_card (j : Fin 4) :
    (universalSixthTailIndices j).card = 4 - j.val := by
  fin_cases j <;> decide

private theorem actualSixthPair_tail_indices_last (j : Fin 4) (h : j.val = 3) :
    universalSixthTailIndices j = {4} := by
  have hj : j = (3 : Fin 4) := Fin.ext h
  subst j
  decide

private theorem actualSixthPair_mul_reorder {R : Type u} [CommRing R] (u v h q : R) :
    (v * u) * (h * q) = (u * q) * (v * h) := by
  calc
    _ = (u * v) * (q * h) := by rw [mul_comm v u, mul_comm h q]
    _ = u * (v * (q * h)) := mul_assoc _ _ _
    _ = u * (q * (v * h)) := congrArg (fun a => u * a) (mul_left_comm v q h)
    _ = _ := (mul_assoc _ _ _).symm

variable (K : Type u) [Field K]

def actualSixthOldPairTail (j : Fin 4) : OldVDense K :=
  gCoeff K (suffixAt K j.castSucc)

private theorem actualSixthPair_suffix_eq_prod (j : Fin 4) :
    suffixAt K j.castSucc = ∏ k ∈ universalSixthTailIndices j, ell K k := by
  rw [universalSixthTailIndices, Finset.prod_filter, Fin.prod_univ_five]
  rfl

theorem actualSixthOldPairTail_read (j : Fin 4) :
    universalOldVDenseToSixth K (actualSixthOldPairTail K j) =
      universalSixthVReciprocal K ^ (universalSixthTailIndices j).card *
        universalSixthBaseRead K (universalSixthTail K j) := by
  rw [actualSixthOldPairTail, universalOldVDenseToSixth_Cartan, actualSixthPair_suffix_eq_prod]
  simp only [universalSixthTail, map_prod, universalOldVCartanToSixth_ell]
  rw [Finset.prod_mul_distrib, Finset.prod_const]

theorem actualSixthOldPairY_read :
    universalOldVDenseToSixth K (gY K) =
      universalSixthBaseRead K (oldUH K) * universalSixthVReciprocal K ^ 2 := by
  change universalOldVDenseToSixth K (oldVOpen K (oldVY K)) = _
  rw [universalOldVDenseToSixth_read, universalOldVToSixth_Y, universalOldVYOnSixth]

/-- The standard sixth frame has denominator tail on slots 0,1,2 and
denominator Y' on slot 3, just as in the actual native sixth chart. -/
def actualSixthStandardFrame (j : Fin 4) : Bool := decide (j.val = 3)

def actualSixthOldPairNumerator (j : Fin 4) : OldVDense K :=
  if j.val = 3 then actualSixthOldPairTail K j else gY K

def actualSixthOldPairDenominator (j : Fin 4) : OldVDense K :=
  if j.val = 3 then gY K else actualSixthOldPairTail K j

def actualSixthOldPairScale (j : Fin 4) : OldUPrincipalV K :=
  universalSixthVReciprocal K ^ (if j.val = 3 then 2 else (universalSixthTailIndices j).card)

theorem actualSixthOldPairScale_unit (j : Fin 4) : IsUnit (actualSixthOldPairScale K j) :=
  (universalSixthCommon_unit_U K).pow _

theorem actualSixthOldPairNumerator_scaled (j : Fin 4) :
    universalOldVDenseToSixth K (actualSixthOldPairNumerator K j) =
      actualSixthOldPairScale K j * universalSixthBaseRead K (universalSixthGraphNumerator K j) := by
  let u₀ := universalSixthVReciprocal K
  let v₀ := universalSixthBaseRead K (oldUV K)
  let h₀ := universalSixthBaseRead K (oldUH K)
  have hv : v₀ * u₀ = 1 := universalSixth_V_mul_reciprocal K
  by_cases hj : j.val = 3
  · rw [actualSixthOldPairNumerator, if_pos hj, actualSixthOldPairTail_read,
      actualSixthOldPairScale, if_pos hj, universalSixthGraphNumerator, if_pos hj,
      universalSixthTail, actualSixthPair_tail_indices_last j hj, Finset.prod_singleton,
      Finset.card_singleton, pow_one, map_mul]
    let l₀ := universalSixthBaseRead K (oldULambda K 4)
    change u₀ * l₀ = u₀ ^ 2 * (v₀ * l₀)
    calc
      _ = (v₀ * u₀) * (u₀ * l₀) := by rw [hv, one_mul]
      _ = _ := by ring
  · rw [actualSixthOldPairNumerator, if_neg hj, actualSixthOldPairY_read,
      actualSixthOldPairScale, if_neg hj, universalSixthGraphNumerator, if_neg hj,
      actualSixthPair_tail_card, map_mul, map_pow]
    change h₀ * u₀ ^ 2 = u₀ ^ (4 - j.val) * (v₀ ^ (2 - j.val) * h₀)
    have he : 4 - j.val = (2 - j.val) + 2 := by
      have hlt := j.isLt
      omega
    calc
      _ = (v₀ * u₀) ^ (2 - j.val) * (h₀ * u₀ ^ 2) := by rw [hv, one_pow, one_mul]
      _ = _ := by
        rw [he, pow_add, mul_pow]
        exact actualSixthPair_mul_reorder _ _ _ _

theorem actualSixthOldPairDenominator_scaled (j : Fin 4) :
    universalOldVDenseToSixth K (actualSixthOldPairDenominator K j) =
      actualSixthOldPairScale K j * universalSixthBaseRead K (universalSixthGraphDenominator K j) := by
  by_cases hj : j.val = 3
  · rw [actualSixthOldPairDenominator, if_pos hj, actualSixthOldPairY_read,
      actualSixthOldPairScale, if_pos hj, universalSixthGraphDenominator, if_pos hj, mul_comm]
  · rw [actualSixthOldPairDenominator, if_neg hj, actualSixthOldPairTail_read,
      actualSixthOldPairScale, if_neg hj, universalSixthGraphDenominator, if_neg hj]

variable [CharZero K]

theorem actualSixthOldPair_ratio_mul_denominator (j : Fin 4) :
    oldUPrincipalVRead K (universalSixthGraphRatio K j) *
        universalOldVDenseToSixth K (actualSixthOldPairDenominator K j) =
      universalOldVDenseToSixth K (actualSixthOldPairNumerator K j) := by
  let F := oldUPrincipalVRead K
  let γ := F (universalSixthGraphRatio K j)
  let d := universalSixthBaseRead K (universalSixthGraphDenominator K j)
  let n := universalSixthBaseRead K (universalSixthGraphNumerator K j)
  let s := actualSixthOldPairScale K j
  have h : γ * d = n := by
    have hh := congrArg F (universalSixthGraphRatio_mul_denominator K j)
    change F (universalSixthGraphRatio K j * oldUBaseToPu K (universalSixthGraphDenominator K j)) =
      F (oldUBaseToPu K (universalSixthGraphNumerator K j)) at hh
    rw [map_mul] at hh
    exact hh
  rw [actualSixthOldPairDenominator_scaled, actualSixthOldPairNumerator_scaled]
  change γ * (s * d) = s * n
  calc
    _ = s * (γ * d) := by ac_rfl
    _ = _ := by rw [h]

#print axioms actualSixthOldPairTail_read
#print axioms actualSixthOldPairY_read
#print axioms actualSixthOldPairScale_unit
#print axioms actualSixthOldPairNumerator_scaled
#print axioms actualSixthOldPairDenominator_scaled
#print axioms actualSixthOldPair_ratio_mul_denominator

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
