import D5ActualKMChainSimpleWallOldVConstantPoint
import D5ActualOrdinaryPolynomialToNativeRelativeLine
import HROriginalKMSecondChartOriginalSurfaceRing

/-! Each actual simple-wall affine piece has the same constant read
from the genuine original Wire surface ring. The scalar is the fixed
original V chart contraction, not an auxiliary surface model. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal UniversalResidual
open HROriginalWireBase HROriginalFirstWire HROriginalFirstRefinement HROriginalSecondToFirst
open HROriginalKMOriginalCartanBase HROriginalKMSecondCartanBase HROriginalSecondChartOriginalSurface
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u
variable (K : Type u) [Field K]

def actualKMChainSimpleWallOldVSurfaceScalar : HROriginalWireBase.Surface K →+* OldVChart K :=
  (actualFirstVCutEquiv K).toRingHom.comp (vRead K)

def actualKMChainSimpleWallWirePointRead (j : Fin 4) : HROriginalWireBase.Surface K →+* ActualKMChainSimpleWallBase K j :=
  (actualKMChainSimpleWallOldVPoint K j).comp (actualKMChainSimpleWallOldVSurfaceScalar K)

theorem actualKMChainSimpleWallWirePointRead_affine (j : Fin 4) (right : Bool) :
    ((nativeOrdinaryLinePolynomialRead (ActualKMChainSimpleWallBase K j)).comp
        (actualKMChainSimpleWallPivotRead K j right)).comp
      (originalPivotSurfaceScalar K (actualKMChainSimpleWallPivotIndex j right)) =
    (MvPolynomial.C : ActualKMChainSimpleWallBase K j →+* LineAffineRing (ActualKMChainSimpleWallBase K j)).comp
       (actualKMChainSimpleWallWirePointRead K j) := by
  apply RingHom.ext
  intro a
  let z := actualKMChainSimpleWallOldVSurfaceScalar K a
  change nativeOrdinaryLinePolynomialRead (ActualKMChainSimpleWallBase K j)
      (actualKMChainSimpleWallOldRead K j right z) =
    MvPolynomial.C (actualKMChainSimpleWallOldVPoint K j z)
  exact (congrArg (nativeOrdinaryLinePolynomialRead (ActualKMChainSimpleWallBase K j))
    (DFunLike.congr_fun (actualKMChainSimpleWallOldVPoint_reads K j right) z).symm).trans
      (nativeOrdinaryLinePolynomialRead_C _ _)

#print axioms actualKMChainSimpleWallWirePointRead_affine
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
