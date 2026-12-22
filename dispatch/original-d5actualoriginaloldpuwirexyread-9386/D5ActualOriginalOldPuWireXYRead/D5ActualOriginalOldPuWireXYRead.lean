import D5GeoKMOriginalFirstUWireSide
import HROriginalKMSecondChartOriginalSurfaceRing
import HROriginalKMOriginalResidualOffWireReads

/-! Read the two remaining original Wire coordinates in the actual
old Pu chart, before applying any unit dilation. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalWireBase HROriginalFirstUWireSide
open HROriginalSecondChartOriginalSurface HROriginalResidualOffWireReads
universe u
variable (K : Type u) [Field K]

abbrev originalOldPuWireXMark : HROriginalWireBase.Surface K :=
  Ideal.Quotient.mk (HROriginalWireBase.EquationIdeal K) (HROriginalWireBase.x K)

theorem originalOldPuSurfaceScalar_reads_X :
    originalSixthSurfaceScalar K (originalOldPuWireXMark K) =
      oldUPrincipalRead K (oldUA K) + oldUBaseToPu K (oldUP K) := by
  change oldUPrincipalRead K (actualFirstUCutEquiv K
    (uRead K (Ideal.Quotient.mk (EquationIdeal K) (x K)))) = _
  have hx : rawInAmbient K (x K) = firstUProdX K := by
    simp only [rawInAmbient, x, MvPolynomial.map_X, firstUProdX]
  rw [originalUSurface_mk, hx]
  change oldUPrincipalRead K (firstUProductCutToChart K (firstUProductCutRead K (firstUProdX K))) =
    oldUPrincipalRead K (oldUA K) + oldUPrincipalRead K (oldUCoeff K (oldUP K))
  rw [firstUProductCutToChart_read, firstURawToChart_X, map_add]

theorem originalOldPuSurfaceScalar_reads_Y :
    originalSixthSurfaceScalar K (originalWireYMark K) =
      oldUBaseToPu K (oldUV K) * oldUPrincipalRead K (oldUA K) +
        oldUBaseToPu K (oldUS K) := by
  change oldUPrincipalRead K (actualFirstUCutEquiv K
    (uRead K (Ideal.Quotient.mk (EquationIdeal K) (y K)))) = _
  have hy : rawInAmbient K (y K) = firstUProdY K := by
    simp only [rawInAmbient, y, MvPolynomial.map_X, firstUProdY]
  rw [originalUSurface_mk, hy]
  change oldUPrincipalRead K (firstUProductCutToChart K (firstUProductCutRead K (firstUProdY K))) =
    oldUPrincipalRead K (oldUCoeff K (oldUV K)) * oldUPrincipalRead K (oldUA K) +
      oldUPrincipalRead K (oldUCoeff K (oldUS K))
  rw [firstUProductCutToChart_read, firstURawToChart_Y, map_add, map_mul]

#print axioms originalOldPuSurfaceScalar_reads_X
#print axioms originalOldPuSurfaceScalar_reads_Y
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
