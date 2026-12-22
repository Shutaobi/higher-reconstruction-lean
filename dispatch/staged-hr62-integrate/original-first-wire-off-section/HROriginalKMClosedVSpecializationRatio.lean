import HROriginalKMClosedVSpecialization
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Exact specialization of the two actual residual numerators.
The exponent is the original ordered pivot index, without reindexing. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open W4Universal UniversalResidual
universe u
variable (K : Type u) [Field K]

def closedVp : ClosedVPivotPoly K := MvPolynomial.X false
def closedVq : ClosedVPivotPoly K := MvPolynomial.X true
def closedVv : ClosedVPivotPoly K := closedVp K * closedVq K

private theorem closedV_factor (r j : Fin 5) (H : Prop) [Decidable H] :
    closedVPivotSpecialize K r (eAtCoeff K r (if H then ell K j else 1)) =
      if H then closedVv K else 1 := by
  by_cases h : H
  · rw [if_pos h, if_pos h]
    exact closedVPivotSpecialize_ell K r j
  · simp only [if_neg h, map_one]

theorem closedVPivotSpecialize_prefix (r : Fin 5) :
    closedVPivotSpecialize K r (eAtCoeff K r (prefixAt K r)) = closedVv K ^ r.val := by
  change closedVPivotSpecialize K r (eAtCoeff K r
    ((if (0 : Fin 5) < r then ell K 0 else 1) *
     (if (1 : Fin 5) < r then ell K 1 else 1) *
     (if (2 : Fin 5) < r then ell K 2 else 1) *
     (if (3 : Fin 5) < r then ell K 3 else 1) *
     (if (4 : Fin 5) < r then ell K 4 else 1))) = _
  simp only [map_mul, closedV_factor]
  fin_cases r <;> simp (disch := decide) <;> ring

theorem closedVPivotSpecialize_suffix (r : Fin 5) :
    closedVPivotSpecialize K r (eAtCoeff K r (suffixAt K r)) = closedVv K ^ (4-r.val) := by
  change closedVPivotSpecialize K r (eAtCoeff K r
    ((if r < (0 : Fin 5) then ell K 0 else 1) *
     (if r < (1 : Fin 5) then ell K 1 else 1) *
     (if r < (2 : Fin 5) then ell K 2 else 1) *
     (if r < (3 : Fin 5) then ell K 3 else 1) *
     (if r < (4 : Fin 5) then ell K 4 else 1))) = _
  simp only [map_mul, closedV_factor]
  fin_cases r <;> simp (disch := decide) <;> ring

theorem closedVPivotSpecialize_oldX (r : Fin 5) :
    closedVPivotSpecialize K r (oldXAt K r) = -(2 * closedVv K ^ r.val * closedVp K) := by
  simp only [oldXAt, map_neg, map_mul, map_ofNat, closedVPivotSpecialize_prefix, pAt,
    closedVPivotSpecialize_PQ, closedVp]

theorem closedVPivotSpecialize_oldY (r : Fin 5) :
    closedVPivotSpecialize K r (oldYAt K r) = closedVq K * closedVv K ^ (4-r.val) := by
  simp only [oldYAt, map_mul, closedVPivotSpecialize_suffix, qAt, closedVPivotSpecialize_PQ, closedVq]

#print axioms closedVPivotSpecialize_prefix
#print axioms closedVPivotSpecialize_suffix
#print axioms closedVPivotSpecialize_oldX
#print axioms closedVPivotSpecialize_oldY
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
