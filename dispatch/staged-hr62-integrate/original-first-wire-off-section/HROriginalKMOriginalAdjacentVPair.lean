import HROriginalKMSixChartSurfaceRingDiagram
import Mathlib.Tactic.FinCases

/-! The literal original adjacent pivot arrows read p_{r+1}=q_r⁻¹
and q_{r+1}=ℓ_{r+1} q_r, in the genuine common ring before taking any
closed fibre. The comparison uses its checked dense injective read. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalAdjacentVPair
open W4Universal UniversalResidual OriginalRatioAmbient
open OriginalRatioAmbient.HROriginalSecondPivotBands OriginalRatioAmbient.HROriginalSecondVAtlasPairs
universe u
variable (K : Type u) [Field K]

private theorem originalPrefixAdjacent (j : Fin 4) :
    prefixAt K j.succ = prefixAt K j.castSucc * ell K j.castSucc := by
  change
    ((if (0 : Fin 5) < j.succ then ell K 0 else 1) *
      (if (1 : Fin 5) < j.succ then ell K 1 else 1) *
      (if (2 : Fin 5) < j.succ then ell K 2 else 1) *
      (if (3 : Fin 5) < j.succ then ell K 3 else 1) *
      (if (4 : Fin 5) < j.succ then ell K 4 else 1)) =
    ((if (0 : Fin 5) < j.castSucc then ell K 0 else 1) *
      (if (1 : Fin 5) < j.castSucc then ell K 1 else 1) *
      (if (2 : Fin 5) < j.castSucc then ell K 2 else 1) *
      (if (3 : Fin 5) < j.castSucc then ell K 3 else 1) *
      (if (4 : Fin 5) < j.castSucc then ell K 4 else 1)) * ell K j.castSucc
  fin_cases j <;> simp (disch := decide) <;> ring

private theorem originalSuffixAdjacent (j : Fin 4) :
    suffixAt K j.castSucc = ell K j.succ * suffixAt K j.succ := by
  change
    ((if j.castSucc < (0 : Fin 5) then ell K 0 else 1) *
      (if j.castSucc < (1 : Fin 5) then ell K 1 else 1) *
      (if j.castSucc < (2 : Fin 5) then ell K 2 else 1) *
      (if j.castSucc < (3 : Fin 5) then ell K 3 else 1) *
      (if j.castSucc < (4 : Fin 5) then ell K 4 else 1)) =
    ell K j.succ * ((if j.succ < (0 : Fin 5) then ell K 0 else 1) *
      (if j.succ < (1 : Fin 5) then ell K 1 else 1) *
      (if j.succ < (2 : Fin 5) then ell K 2 else 1) *
      (if j.succ < (3 : Fin 5) then ell K 3 else 1) *
      (if j.succ < (4 : Fin 5) then ell K 4 else 1))
  fin_cases j <;> simp (disch := decide) <;> ring

variable [CharZero K] (j : Fin 4)

abbrev OriginalAdjacentVPair :=
  SwitchedPivot K j.castSucc (slotBand j.castSucc j.succ)

def originalAdjacentVPairLeft : EAt K j.castSucc →+* OriginalAdjacentVPair K j :=
  openSwitchedPivot K j.castSucc (slotBand j.castSucc j.succ)

def originalAdjacentVPairRight : EAt K j.succ →+* OriginalAdjacentVPair K j :=
  (vAtlasTRing K j.castSucc j.succ).comp (openSwitchedPivot K j.succ (slotBand j.succ j.castSucc))

private def originalAdjacentVPairDense : OriginalAdjacentVPair K j →+* OldVDense K :=
  localizedResidualSigma K j.castSucc (slotBand j.castSucc j.succ)

private theorem originalAdjacentVPairLeft_read (x : EAt K j.castSucc) :
    originalAdjacentVPairDense K j (originalAdjacentVPairLeft K j x) =
      residualDenseSigma K j.castSucc x :=
  localizedResidualSigma_read K j.castSucc (slotBand j.castSucc j.succ) x

private theorem originalAdjacentVPairRight_read (x : EAt K j.succ) :
    originalAdjacentVPairDense K j (originalAdjacentVPairRight K j x) =
      residualDenseSigma K j.succ x := by
  change localizedResidualSigma K j.castSucc (slotBand j.castSucc j.succ)
    (vAtlasTRing K j.castSucc j.succ (openSwitchedPivot K j.succ (slotBand j.succ j.castSucc) x)) = _
  rw [vAtlasTRing_dense, localizedResidualSigma_read]

theorem originalAdjacentVPair_inversePQ :
    originalAdjacentVPairLeft K j (qAt K j.castSucc) *
      originalAdjacentVPairRight K j (pAt K j.succ) = 1 := by
  apply (localizedResidualSigma_injective K j.castSucc (slotBand j.castSucc j.succ))
  change originalAdjacentVPairDense K j (originalAdjacentVPairLeft K j (qAt K j.castSucc) *
    originalAdjacentVPairRight K j (pAt K j.succ)) = originalAdjacentVPairDense K j 1
  rw [map_mul, map_one, originalAdjacentVPairLeft_read, originalAdjacentVPairRight_read,
    residualDenseSigma_Q, residualDenseSigma_P]
  have hs : gCoeff K (suffixAt K j.castSucc) =
      gCoeff K (ell K j.succ) * gCoeff K (suffixAt K j.succ) := by
    rw [← map_mul, originalSuffixAdjacent]
  calc
    _ = (gY K * gInvY K) * (gCoeff K (suffixAt K j.castSucc) * oldInvSuffix K j.castSucc) := by
      rw [hs, oldDenseQAt, oldDensePAt]
      ac_rfl
    _ = 1 := by rw [universal_w4_old_dense_y_unit, oldSuffixMulInv, one_mul]

theorem originalAdjacentVPair_q_equal :
    originalAdjacentVPairRight K j (qAt K j.succ) =
      originalAdjacentVPairLeft K j (qAt K j.castSucc) *
        originalAdjacentVPairLeft K j (eAtCoeff K j.castSucc (ell K j.succ)) := by
  apply (localizedResidualSigma_injective K j.castSucc (slotBand j.castSucc j.succ))
  change originalAdjacentVPairDense K j (originalAdjacentVPairRight K j (qAt K j.succ)) =
      originalAdjacentVPairDense K j (originalAdjacentVPairLeft K j (qAt K j.castSucc) *
        originalAdjacentVPairLeft K j (eAtCoeff K j.castSucc (ell K j.succ)))
  rw [map_mul, originalAdjacentVPairRight_read, originalAdjacentVPairLeft_read,
    originalAdjacentVPairLeft_read, residualDenseSigma_Q, residualDenseSigma_Q, residualDenseSigma_C,
    oldDenseQAt, oldDenseQAt, oldInvSuffix, oldInvSuffix, originalPrefixAdjacent, map_mul]
  ac_rfl

#print axioms originalAdjacentVPair_inversePQ
#print axioms originalAdjacentVPair_q_equal
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalAdjacentVPair
