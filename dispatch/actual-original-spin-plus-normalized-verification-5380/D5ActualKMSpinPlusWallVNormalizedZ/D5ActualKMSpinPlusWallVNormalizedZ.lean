import D5ActualKMSpinPlusWallV2OldCoordinates
import D5ActualFirstVNormalizationOnOriginalPivots

/-! The actual normalized Z coordinate of the r=2 plus-wall affine
piece is constant, −b₃², despite its genuine V ratio varying. This
uses the original chart relation Y′=Z+V². Other Wire coordinates and
the sixth-chart crossover remain separate. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal UniversalResidual
universe u
variable (K : Type u) [Field K]

def actualKMSpinPlusWallVNormalizedRead :
    Polynomial (OldUBase K) →+* Polynomial (ActualKMSpinPlusWallBase K) :=
  (actualKMSpinPlusWallPivotRead K).comp (firstVOriginalNormalizedPivotRead K 2)

theorem actualKMSpinPlusWallVNormalizedRead_ratio :
    actualKMSpinPlusWallVNormalizedRead K (Polynomial.C (oldUV K)) = Polynomial.X := by
  rw [actualKMSpinPlusWallVNormalizedRead, RingHom.comp_apply, firstVOriginalNormalizedPivotRead_v,
    actualKMSpinPlusWallPivotRead_coeff]
  exact actualKMSpinPlusWallCoeff_X K none

theorem actualKMSpinPlusWallVNormalizedRead_Z :
    actualKMSpinPlusWallVNormalizedRead K (Polynomial.C (oldUZ K)) =
      -Polynomial.C ((actualKMSpinPlusWallRead K (MvPolynomial.X (3 : Fin 5))) ^ 2) := by
  let F := actualKMSpinPlusWallVNormalizedRead K
  let z : Polynomial (ActualKMSpinPlusWallBase K) :=
    Polynomial.C ((actualKMSpinPlusWallRead K (MvPolynomial.X (3 : Fin 5))) ^ 2)
  have hY : F (firstVActualYPrimePoly K) = Polynomial.X ^ 2 - z := by
    change actualKMSpinPlusWallPivotRead K (firstVOriginalNormalizedPivotRead K 2 (firstVActualYPrimePoly K)) = _
    rw [firstVOriginalNormalizedPivotRead_yPrime, actualKMSpinPlusWallPivot_oldY]
  have hV : F (Polynomial.C (oldUV K)) = Polynomial.X := actualKMSpinPlusWallVNormalizedRead_ratio K
  have hp : firstVActualYPrimePoly K =
      Polynomial.C (oldUZ K) + (Polynomial.C (oldUV K)) ^ 2 := by
    change Polynomial.C (oldUZ K + oldUV K ^ 2) = _
    rw [map_add, map_pow]
  have hz : F (Polynomial.C (oldUZ K)) + Polynomial.X ^ 2 = Polynomial.X ^ 2 - z := by
    calc
      _ = F (Polynomial.C (oldUZ K) + (Polynomial.C (oldUV K)) ^ 2) := by rw [map_add, map_pow, hV]
      _ = F (firstVActualYPrimePoly K) := congrArg F hp.symm
      _ = _ := hY
  exact add_right_cancel (hz.trans (show Polynomial.X ^ 2 - z = -z + Polynomial.X ^ 2 by ring))

#print axioms actualKMSpinPlusWallVNormalizedRead_ratio
#print axioms actualKMSpinPlusWallVNormalizedRead_Z
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
