import D5ActualOriginalOldWireAffineField
import D5ActualOriginalResidualFibreEquationVanishing

/-! On each actual pre-arc V pivot, the original Ẑ fixes exactly
the same nonzero residual polynomial as on later base changes.
Here the forming field map has the old Wire itself as its source. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5ActualAffine
open W4Universal UniversalResidual HROriginalSecondChartOriginalSurface HROriginalResidualOffWireReads
open HROriginalOldWireFieldFibre
universe u
variable {K F : Type u} [Field K] [Field F]
variable (r : Fin 5) (rho : HROriginalWireBase.Surface K →+* F)

def originalOldResidualWireFibrePolynomial : MvPolynomial Bool F :=
  actualPivotFibreEquation (fun j => rho (originalWireRootMark K j)) r (rho (originalWireZMark K))

theorem originalOldPivotWireRoot_read (j : Fin 5) :
    originalPivotSurfaceScalar K r (originalWireRootMark K j) =
      eAtCoeff K r (MvPolynomial.X (some j)) := by
  change oldToResidual K r (residualWireRead K (originalWireRootMark K j)) = _
  rw [residualWire_root_read, oldToResidual_C]

theorem originalOldResidualWireFibrePolynomial_killed :
    originalResidualFibreMap r
        (originalOldWireAffineField_scalar (originalPivotSurfaceScalar K r) rho)
        (originalOldWireAffineField_source (originalPivotSurfaceScalar K r) rho)
        (originalOldResidualWireFibrePolynomial r rho) = 0 := by
  apply originalResidualFibreEquation_killed
  · intro j
    exact (congrArg (originalOldWireAffineField_source (originalPivotSurfaceScalar K r) rho)
      (originalOldPivotWireRoot_read (K := K) r j).symm).trans
      (originalOldWireAffineField_reads_wire (originalPivotSurfaceScalar K r) rho (originalWireRootMark K j))
  · exact originalOldWireAffineField_reads_wire (originalPivotSurfaceScalar K r) rho (originalWireZMark K)

#print axioms originalOldPivotWireRoot_read
#print axioms originalOldResidualWireFibrePolynomial_killed
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
