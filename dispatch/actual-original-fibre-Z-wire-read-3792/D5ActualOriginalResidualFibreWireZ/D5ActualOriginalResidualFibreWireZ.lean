import HROriginalKMOriginalResidualOffWireReads
import HROriginalKMSecondChartOriginalSurfaceRing
import D5ActualOriginalResidualRelativeJet

/-! The `Ẑ` equation on a fibre is read from the actual original chart
map, with the original index r and ordered roots. The factor q times
the strict suffix and v=pq−b_r are the literal verified expressions. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal UniversalResidual HROriginalSecondChartOriginalSurface HROriginalResidualOffWireReads
universe u
variable (K : Type u) [Field K] (r : Fin 5)

theorem originalResidualFibreWireZ_reads :
    originalPivotSurfaceScalar K r (originalWireZMark K) =
      qAt K r * eAtCoeff K r (suffixAt K r) -
        (pAt K r * qAt K r - eAtCoeff K r (MvPolynomial.X (some r))) ^ 2 := by
  change oldToResidual K r (residualWireRead K (originalWireZMark K)) = _
  rw [residualWire_Z_read, originalOldVZ, map_sub, map_pow, oldToResidual_Y, originalOldVU,
    oldToResidual_C]
  change oldYAt K r - (residualPivotV K r) ^ 2 = _
  rw [residualPivotV_reads]
  rfl

#print axioms originalResidualFibreWireZ_reads
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
