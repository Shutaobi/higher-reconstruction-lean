import D5ActualKMChainSimpleWallLaurentPair
import D5ActualKMOriginalAdjacentPairAllOldV

/-! Exact right-hand coordinates in the same actual Laurent
intersection. The p-coordinate is the usual reciprocal of the left
q-coordinate and the other coordinate is zero on the literal wall. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal UniversalResidual OriginalRatioAmbient HROriginalKMOriginalAdjacentVPair
universe u
variable (K : Type u) [Field K] [CharZero K]

def actualKMChainSimpleWallLaurentVariable (j : Fin 4) : ActualKMChainSimpleWallLaurent K j :=
  algebraMap (Polynomial (ActualKMChainSimpleWallBase K j)) (ActualKMChainSimpleWallLaurent K j) Polynomial.X

theorem actualKMChainSimpleWallPairRead_right_coeff (j : Fin 4) (a : W4Universal.Cartan K) :
    actualKMChainSimpleWallPairRead K j (originalAdjacentVPairRight K j (eAtCoeff K j.succ a)) =
      algebraMap (Polynomial (ActualKMChainSimpleWallBase K j)) (ActualKMChainSimpleWallLaurent K j)
        (actualKMChainSimpleWallCoeff K j a) := by
  rw [originalAdjacentVPair_same_all_coefficients, actualKMChainSimpleWallPairRead_left]
  change algebraMap (Polynomial (ActualKMChainSimpleWallBase K j)) (ActualKMChainSimpleWallLaurent K j)
    (actualKMChainSimpleWallPivotRead K j false (eAtCoeff K j.castSucc a)) = _
  exact congrArg (algebraMap (Polynomial (ActualKMChainSimpleWallBase K j)) (ActualKMChainSimpleWallLaurent K j))
    (actualKMChainSimpleWallPivotRead_coeff K j false a)

theorem actualKMChainSimpleWallPairRead_right_q (j : Fin 4) :
    actualKMChainSimpleWallPairRead K j (originalAdjacentVPairRight K j (qAt K j.succ)) = 0 := by
  have hz : actualKMChainSimpleWallPairRead K j
      (originalAdjacentVPairLeft K j (eAtCoeff K j.castSucc (ell K j.succ))) = 0 := by
    rw [actualKMChainSimpleWallPairRead_left]
    change algebraMap (Polynomial (ActualKMChainSimpleWallBase K j)) (ActualKMChainSimpleWallLaurent K j)
      (actualKMChainSimpleWallPivotRead K j false (eAtCoeff K j.castSucc (ell K j.succ))) = 0
    exact (congrArg (algebraMap (Polynomial (ActualKMChainSimpleWallBase K j)) (ActualKMChainSimpleWallLaurent K j))
      ((actualKMChainSimpleWallPivotRead_coeff K j false (ell K j.succ)).trans
        (actualKMChainSimpleWallCoeff_right_factor K j))).trans (map_zero _)
  rw [originalAdjacentVPair_q_equal, map_mul, hz, mul_zero]

theorem actualKMChainSimpleWallPairRead_right_p_inverse (j : Fin 4) :
    actualKMChainSimpleWallPairRead K j (originalAdjacentVPairRight K j (pAt K j.succ)) =
      IsLocalization.Away.invSelf (S := ActualKMChainSimpleWallLaurent K j)
        (Polynomial.X : Polynomial (ActualKMChainSimpleWallBase K j)) := by
  let t := actualKMChainSimpleWallLaurentVariable K j
  let p := actualKMChainSimpleWallPairRead K j (originalAdjacentVPairRight K j (pAt K j.succ))
  let i : ActualKMChainSimpleWallLaurent K j :=
    IsLocalization.Away.invSelf (Polynomial.X : Polynomial (ActualKMChainSimpleWallBase K j))
  have h : t * p = 1 := by
    have hh := congrArg (actualKMChainSimpleWallPairRead K j) (originalAdjacentVPair_inversePQ K j)
    rw [map_mul, map_one, actualKMChainSimpleWallPairRead_left] at hh
    change algebraMap (Polynomial (ActualKMChainSimpleWallBase K j)) (ActualKMChainSimpleWallLaurent K j)
      (actualKMChainSimpleWallPivotRead K j false (qAt K j.castSucc)) * p = 1 at hh
    have hq : actualKMChainSimpleWallPivotRead K j false (qAt K j.castSucc) = Polynomial.X := by
      simpa [actualKMChainSimpleWallPivotVariable] using actualKMChainSimpleWallPivotRead_q K j false
    rw [hq] at hh
    exact hh
  have hi : t * i = 1 :=
    IsLocalization.Away.mul_invSelf (S := ActualKMChainSimpleWallLaurent K j) Polynomial.X
  calc
    p = (i * t) * p := by rw [mul_comm i t, hi, one_mul]
    _ = i * (t * p) := mul_assoc _ _ _
    _ = i := by rw [h, mul_one]

#print axioms actualKMChainSimpleWallPairRead_right_coeff
#print axioms actualKMChainSimpleWallPairRead_right_q
#print axioms actualKMChainSimpleWallPairRead_right_p_inverse
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
