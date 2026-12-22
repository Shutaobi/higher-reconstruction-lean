import D5ActualKMSpinPlusWallOriginWireClosedScalar
import D5ActualKMSpinPlusWallCartanOriginLegs

/-! The actual original V₂ origin leg contracts to exactly the same
closed Wire scalar, retaining the original polynomial coordinate. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondChartOriginalSurface HROriginalKMClosedWireOrigin
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i^2 = -1)

theorem actualKMSpinPlusWallOriginVPivotWire :
    (actualKMSpinPlusWallOriginVPivotRead K).comp (originalPivotSurfaceScalar K 2) =
      Polynomial.C.comp (originalWireClosedScalar K c i hi) := by
  apply RingHom.ext
  intro z
  have hz := RingHom.congr_fun (actualKMSpinPlusWallOriginalVPivotWirePoint K) z
  change actualKMSpinPlusWallPivotRead K (originalPivotSurfaceScalar K 2 z) =
    Polynomial.C (actualKMSpinPlusWallWirePointRead K z) at hz
  change Polynomial.map (actualKMSpinPlusWallCartanOrigin K)
      (actualKMSpinPlusWallPivotRead K (originalPivotSurfaceScalar K 2 z)) =
      Polynomial.C (originalWireClosedScalar K c i hi z)
  rw [hz,Polynomial.map_C]
  exact congrArg Polynomial.C (RingHom.congr_fun (actualKMSpinPlusWallOriginWirePoint_closedScalar K c i hi) z)

#print axioms actualKMSpinPlusWallOriginVPivotWire
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
