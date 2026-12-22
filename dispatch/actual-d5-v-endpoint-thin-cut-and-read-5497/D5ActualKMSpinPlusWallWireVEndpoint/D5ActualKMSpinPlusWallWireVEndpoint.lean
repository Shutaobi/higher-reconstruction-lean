import D5ActualKMSpinPlusWallWireVQuotientRead
import HROriginalKMSecondChartOriginalSurfaceRing

/-! Relate the independently checked original V quotient factor to
the actual V₂ scalar, using only named ring homomorphism associativity. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal UniversalResidual Polynomial HROriginalWireBase HROriginalSecondChartOriginalSurface
universe u
variable (K : Type u) [Field K]

theorem actualKMSpinPlusWallVRawToOriginalWire :
    readSurface K (actualKMSpinPlusWallVRawWireRead K) (actualKMSpinPlusWallVRawWireRead_kills K) =
      (actualKMSpinPlusWallPivotRead K).comp (originalPivotSurfaceScalar K 2) := by
  let e := (actualFirstVCutEquiv K).toRingHom
  let b := oldToResidual K (2 : Fin 5)
  let p := actualKMSpinPlusWallPivotRead K
  calc
    _ = (actualKMSpinPlusWallFirstVCutRead K).comp (vRead K) := actualKMSpinPlusWallVRaw_descendsViaCut K
    _ = (p.comp b).comp (e.comp (vRead K)) := RingHom.comp_assoc (vRead K) e (p.comp b)
    _ = _ := RingHom.comp_assoc (e.comp (vRead K)) b p

#print axioms actualKMSpinPlusWallVRawToOriginalWire
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
