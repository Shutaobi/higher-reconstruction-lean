import D5ActualKMSpinPlusWallV2Affine
import HROriginalKMOriginalArcPivotPolynomialReads

/-! Specialize only the actual Cartan coefficients of the native V₂
polynomial chart. Keep the two pivot variables before imposing q=1. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal UniversalResidual HROriginalKMPivotArcPolynomial
universe u
variable (K : Type u) [Field K]

def actualKMSpinPlusWallV2AmbientRead : EAt K 2 →+* MvPolynomial Bool (ActualKMSpinPlusWallBase K) :=
  (MvPolynomial.map (actualKMSpinPlusWallRead K)).comp (originalResidualPolynomialEquiv K 2).toRingHom

theorem actualKMSpinPlusWallV2AmbientRead_p :
    actualKMSpinPlusWallV2AmbientRead K (pAt K 2) = MvPolynomial.X false := by
  change (MvPolynomial.map (actualKMSpinPlusWallRead K))
    (originalResidualPolynomialEquiv K 2 (eAtMk K 2 (MvPolynomial.X false))) = _
  rw [originalResidualPolynomialEquiv_reads_PQ, MvPolynomial.map_X]

theorem actualKMSpinPlusWallV2AmbientRead_q :
    actualKMSpinPlusWallV2AmbientRead K (qAt K 2) = MvPolynomial.X true := by
  change (MvPolynomial.map (actualKMSpinPlusWallRead K))
    (originalResidualPolynomialEquiv K 2 (eAtMk K 2 (MvPolynomial.X true))) = _
  rw [originalResidualPolynomialEquiv_reads_PQ, MvPolynomial.map_X]

theorem actualKMSpinPlusWallV2AmbientRead_C (a : OriginalResidualBase K) :
    actualKMSpinPlusWallV2AmbientRead K (originalResidualBScalar K 2 a) =
      MvPolynomial.C (actualKMSpinPlusWallRead K a) := by
  let e := originalResidualPolynomialEquiv K 2
  have h : e (originalResidualBScalar K 2 a) = MvPolynomial.C a := e.commutes a
  change MvPolynomial.map (actualKMSpinPlusWallRead K) (e (originalResidualBScalar K 2 a)) = _
  rw [h, MvPolynomial.map_C]

#print axioms actualKMSpinPlusWallV2AmbientRead_p
#print axioms actualKMSpinPlusWallV2AmbientRead_q
#print axioms actualKMSpinPlusWallV2AmbientRead_C
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
