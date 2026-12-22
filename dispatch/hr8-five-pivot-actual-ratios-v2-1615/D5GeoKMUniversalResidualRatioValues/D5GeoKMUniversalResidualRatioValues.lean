import D5GeoKMUniversalResidualPivot
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Finite products and literal ratio values in the five original residual
pivots on the old v-chart. This is still a calculation in the universal
pivot rings, before Cartan specialization. It is not a construction of the
underlying projective closure, and has no assumptions about its covering. -/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual
universe u
open W4Universal
variable (K : Type u) [CommRing K]

private def foldFive (f : Fin 5 → Cartan K) : Cartan K :=
  f 0 * f 1 * f 2 * f 3 * f 4

def prefixAt (r : Fin 5) : Cartan K :=
  foldFive K fun k => if k < r then ell K k else 1

def suffixAt (r : Fin 5) : Cartan K :=
  foldFive K fun k => if r < k then ell K k else 1

def strictBetween (j r : Fin 5) : Cartan K :=
  foldFive K fun k => if j < k ∧ k < r then ell K k else 1

def rightInterval (r j : Fin 5) : Cartan K :=
  foldFive K fun k => if r < k ∧ k ≤ j then ell K k else 1

theorem pivot_cartan_full (r : Fin 5) :
    prefixAt K r * ell K r * suffixAt K r = vProduct K := by
  fin_cases r <;>
    simp (disch := decide) [prefixAt, suffixAt, foldFive, vProduct, headProduct] <;> ring

theorem pivot_cartan_tail_left (j r : Fin 5) (h : j < r) :
    ell K r * (strictBetween K j r * suffixAt K r) = suffixAt K j := by
  change j.val < r.val at h
  fin_cases j <;> fin_cases r <;> norm_num at h <;>
    simp (disch := decide) [strictBetween, suffixAt, foldFive] <;> ring

theorem pivot_cartan_tail_right (j r : Fin 5) (h : ¬ j < r) :
    rightInterval K r j * suffixAt K j = suffixAt K r := by
  change ¬ j.val < r.val at h
  fin_cases j <;> fin_cases r <;> norm_num at h <;>
    simp (disch := decide) [rightInterval, suffixAt, foldFive] <;> ring

def oldXAt (r : Fin 5) : EAt K r := -(2 * eAtCoeff K r (prefixAt K r) * pAt K r)
def oldYAt (r : Fin 5) : EAt K r := qAt K r * eAtCoeff K r (suffixAt K r)

-- Index j labels the (j+1)st of the old four projective ratios.
-- The chart reads V_j/U_j for j < r and U_j/V_j otherwise.
def projectiveValueAt (r : Fin 5) (j : Fin 4) : EAt K r :=
  if j.castSucc < r then pAt K r * eAtCoeff K r (strictBetween K j.castSucc r)
  else qAt K r * eAtCoeff K r (rightInterval K r j.castSucc)

def originalUAt (r : Fin 5) (j : Fin 4) : EAt K r :=
  if j.castSucc < r then 1 else projectiveValueAt K r j
def originalVAt (r : Fin 5) (j : Fin 4) : EAt K r :=
  if j.castSucc < r then projectiveValueAt K r j else 1

theorem pivot_old_ambient_relation (r : Fin 5) :
    oldXAt K r * oldYAt K r + 2 * eAtCoeff K r (vProduct K) = 0 := by
  have hpv : eAtCoeff K r (vProduct K) =
      eAtCoeff K r (prefixAt K r) * eAtCoeff K r (ell K r) *
        eAtCoeff K r (suffixAt K r) := by
    rw [← map_mul, ← map_mul, pivot_cartan_full K r]
  change (-(2 * eAtCoeff K r (prefixAt K r) * pAt K r)) *
    (qAt K r * eAtCoeff K r (suffixAt K r)) + 2 * eAtCoeff K r (vProduct K) = 0
  rw [hpv]
  calc
    _ = (2 * eAtCoeff K r (prefixAt K r)) *
        (eAtCoeff K r (ell K r) - pAt K r * qAt K r) *
        eAtCoeff K r (suffixAt K r) := by ring
    _ = 0 := by rw [universal_residual_pq K r, sub_self, mul_zero, zero_mul]

theorem pivot_original_positive_row (r : Fin 5) (j : Fin 4) :
    oldYAt K r * originalVAt K r j =
      originalUAt K r j * eAtCoeff K r (suffixAt K j.castSucc) := by
  by_cases h : j.castSucc < r
  · simp only [oldYAt, originalVAt, originalUAt, projectiveValueAt, if_pos h, one_mul]
    calc
      _ = (pAt K r * qAt K r) *
          eAtCoeff K r (strictBetween K j.castSucc r * suffixAt K r) := by
        rw [map_mul]
        ring
      _ = _ := by
        rw [universal_residual_pq K r, ← map_mul, pivot_cartan_tail_left K j.castSucc r h]
  · simp only [oldYAt, originalVAt, originalUAt, projectiveValueAt, if_neg h, mul_one]
    rw [mul_assoc, ← map_mul, pivot_cartan_tail_right K j.castSucc r h]

theorem pivot_four_old_values :
    oldXAt K (3 : Fin 5) = W4Universal.ratioValue K .xPrime ∧
    oldYAt K (3 : Fin 5) = W4Universal.ratioValue K .yPrime ∧
    projectiveValueAt K (3 : Fin 5) (0 : Fin 4) = W4Universal.ratioValue K .xi1 ∧
    projectiveValueAt K (3 : Fin 5) (1 : Fin 4) = W4Universal.ratioValue K .xi2 ∧
    projectiveValueAt K (3 : Fin 5) (2 : Fin 4) = W4Universal.ratioValue K .xi3 ∧
    projectiveValueAt K (3 : Fin 5) (3 : Fin 4) = W4Universal.ratioValue K .eta4 := by
  change oldXAt K 3 = -(2 * eAtCoeff K 3 (headProduct K) * pAt K 3) ∧
    oldYAt K 3 = qAt K 3 * eAtCoeff K 3 (ell K 4) ∧
    projectiveValueAt K 3 0 = pAt K 3 * eAtCoeff K 3 (ell K 1) * eAtCoeff K 3 (ell K 2) ∧
    projectiveValueAt K 3 1 = pAt K 3 * eAtCoeff K 3 (ell K 2) ∧
    projectiveValueAt K 3 2 = pAt K 3 ∧ projectiveValueAt K 3 3 = qAt K 3
  simp (disch := decide) [oldXAt, oldYAt, projectiveValueAt, headProduct, prefixAt,
    suffixAt, strictBetween, rightInterval, foldFive, map_mul, mul_assoc]

#print axioms pivot_cartan_full
#print axioms pivot_cartan_tail_left
#print axioms pivot_cartan_tail_right
#print axioms pivot_old_ambient_relation
#print axioms pivot_original_positive_row
#print axioms pivot_four_old_values

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual
