import HROriginalKMOriginalResidualAffRead
import HROriginalKMOriginalResidualOffFactors

/-! The final pivot over D(Y′). The recovered q coordinate is the
actual old Y′, so the omitted factors are not artificially inverted. -/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual.HROriginalResidualOffY

open W4Universal HROriginalResidualOffRecover HROriginalResidualOffFactors HROriginalResidualAffRead
universe u
variable (K : Type u) [Field K]
local notation "r" => (4 : Fin 5)

local instance offYOldRing : CommRing (OldVChart K) := Ideal.Quotient.commRing (oldVChartIdeal K)
local instance offYPivotRing : CommRing (EAt K r) := Ideal.Quotient.commRing (pivotAtIdeal K r)

abbrev OriginalOffY := Localization.Away (oldVY K)

def originalOffYRead : OldVChart K →+* OriginalOffY K := algebraMap _ _

def originalOffYInv : OriginalOffY K :=
  IsLocalization.Away.invSelf (S := OriginalOffY K) (oldVY K)

theorem originalOffY_unit : originalOffYRead K (oldVY K) * originalOffYInv K = 1 :=
  IsLocalization.Away.mul_invSelf (S := OriginalOffY K) (oldVY K)

theorem originalOffY_beta : offPivotBeta K r = 1 := by
  simp (disch := decide) only [offPivotBeta, offSuffix_prod, Fin.prod_univ_five, if_neg, mul_one, map_one]

def originalOffYP : OriginalOffY K := originalOffYRead K (offPivotMiddle K r) * originalOffYInv K
def originalOffYQ : OriginalOffY K := originalOffYRead K (oldVY K)

private theorem originalOffYPQ :
    originalOffYP K * originalOffYQ K = (originalOffYRead K).comp (oldVCoeff K) (ell K r) := by
  change (originalOffYRead K (offPivotMiddle K r) * originalOffYInv K) *
    originalOffYRead K (oldVY K) = originalOffYRead K (offPivotMiddle K r)
  calc
    _ = originalOffYRead K (offPivotMiddle K r) *
        (originalOffYRead K (oldVY K) * originalOffYInv K) := by ac_rfl
    _ = _ := by rw [originalOffY_unit, mul_one]

def originalOffYSection : EAt K r →+* OriginalOffY K :=
  residualAffineRead K r ((originalOffYRead K).comp (oldVCoeff K)) (originalOffYP K) (originalOffYQ K) (originalOffYPQ K)

theorem originalOffYSection_C (a : Cartan K) :
    originalOffYSection K (eAtCoeff K r a) = originalOffYRead K (oldVCoeff K a) :=
  residualAffineRead_C K r _ _ _ _ a

theorem originalOffYSection_P : originalOffYSection K (pAt K r) = originalOffYP K :=
  residualAffineRead_P K r _ _ _ _

theorem originalOffYSection_Q : originalOffYSection K (qAt K r) = originalOffYQ K :=
  residualAffineRead_Q K r _ _ _ _

theorem originalOffYSection_old :
    (originalOffYSection K).comp (oldToResidual K r) = originalOffYRead K := by
  apply residualAffineRead_fromOld K r
  · change originalOffYRead K (offPivotAlpha K r) *
      (originalOffYRead K (offPivotMiddle K r) * originalOffYInv K) = originalOffYRead K (oldVX K)
    calc
      _ = originalOffYRead K (offPivotAlpha K r * offPivotMiddle K r) * originalOffYInv K := by
        rw [map_mul, mul_assoc]
      _ = originalOffYRead K (oldVX K * oldVY K) * originalOffYInv K := by
        rw [oldVActualXY_factor_at, originalOffY_beta, mul_one]
      _ = _ := by rw [map_mul, mul_assoc, originalOffY_unit, mul_one]
  · rw [originalOffY_beta, map_one, mul_one, originalOffYQ]

#print axioms originalOffY_unit
#print axioms originalOffY_beta
#print axioms originalOffYSection_C
#print axioms originalOffYSection_P
#print axioms originalOffYSection_Q
#print axioms originalOffYSection_old

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual.HROriginalResidualOffY
