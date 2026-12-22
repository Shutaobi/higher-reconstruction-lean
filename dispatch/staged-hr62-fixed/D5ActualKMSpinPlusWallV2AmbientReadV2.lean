import D5ActualKMSpinPlusWallV2Affine
import HROriginalKMOriginalArcPivotPolynomialReads

/-! Specialize only the actual Cartan coefficients of the native V₂
polynomial chart. Keep both pivot variables before imposing q=1. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal UniversalResidual HROriginalKMPivotArcPolynomial
universe u
variable (K : Type u) [Field K]

local instance actualKMSpinPlusV2AmbientAlgebra :
    Algebra (OriginalResidualBase K) (EAt K 2) :=
  (originalResidualBScalar K 2).toAlgebra

def actualKMSpinPlusWallV2AmbientRead : EAt K 2 →+* MvPolynomial Bool (ActualKMSpinPlusWallBase K) :=
  (MvPolynomial.map (actualKMSpinPlusWallRead K)).comp (originalResidualPolynomialEquiv K 2).toRingHom

theorem actualKMSpinPlusWallV2AmbientRead_p :
    actualKMSpinPlusWallV2AmbientRead K (pAt K 2) = MvPolynomial.X false := by
  let m : MvPolynomial Bool (OriginalResidualBase K) →+* _ := MvPolynomial.map (actualKMSpinPlusWallRead K)
  calc
    actualKMSpinPlusWallV2AmbientRead K (pAt K 2) =
        m (originalResidualPolynomialEquiv K 2 (pAt K 2)) := rfl
    _ = m (MvPolynomial.X false) := congrArg m (originalResidualPolynomialEquiv_reads_PQ K 2 false)
    _ = _ := MvPolynomial.map_X _ _

theorem actualKMSpinPlusWallV2AmbientRead_q :
    actualKMSpinPlusWallV2AmbientRead K (qAt K 2) = MvPolynomial.X true := by
  let m : MvPolynomial Bool (OriginalResidualBase K) →+* _ := MvPolynomial.map (actualKMSpinPlusWallRead K)
  calc
    actualKMSpinPlusWallV2AmbientRead K (qAt K 2) =
        m (originalResidualPolynomialEquiv K 2 (qAt K 2)) := rfl
    _ = m (MvPolynomial.X true) := congrArg m (originalResidualPolynomialEquiv_reads_PQ K 2 true)
    _ = _ := MvPolynomial.map_X _ _

theorem actualKMSpinPlusWallV2AmbientRead_C (a : OriginalResidualBase K) :
    actualKMSpinPlusWallV2AmbientRead K (originalResidualBScalar K 2 a) =
      MvPolynomial.C (actualKMSpinPlusWallRead K a) := by
  let e := originalResidualPolynomialEquiv K 2
  let m : MvPolynomial Bool (OriginalResidualBase K) →+* _ := MvPolynomial.map (actualKMSpinPlusWallRead K)
  have h : e (originalResidualBScalar K 2 a) = MvPolynomial.C a := e.commutes a
  calc
    actualKMSpinPlusWallV2AmbientRead K (originalResidualBScalar K 2 a) =
        m (e (originalResidualBScalar K 2 a)) := rfl
    _ = m (MvPolynomial.C a) := congrArg m h
    _ = _ := MvPolynomial.map_C _ _

#print axioms actualKMSpinPlusWallV2AmbientRead_p
#print axioms actualKMSpinPlusWallV2AmbientRead_q
#print axioms actualKMSpinPlusWallV2AmbientRead_C
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
