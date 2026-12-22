import HigherReconstruction.HRMarkedCFPublishedChartA531
import HigherReconstruction.HHAngularCFMatrixFormula

/-! Explicit Phase 1 use of Cattaneo–Felder Proposition A.5: the external coefficient law is written at the actual printed Eq. (9) matrix, on the genuine fixed graph frame. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Unsuspend
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow
open HigherReconstruction.OddRoof.DiscChart
universe z z'
variable {K : Type z} {K' : Type z'} [Field K] [LinearOrder K] [Field K'] [LinearOrder K']
    {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
    (A : Star.Analytic K k) (B : Star.Analytic K' k)
    (o : Weight.Labels I) (P : Palette k I)

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 130000

/-- The fixed printed graph-frame order is legitimate. Only the
ordinary published equation (9) on that order is requested. -/
theorem originalCF_publishedEq9AtFrame31
    (published : Seven (Grid.CFSource.B o k)
      (Cross.Matrix.matrixComponent B o P (fun _ _ => frame))) :
    PropositionA5 B o P := by
  have orders : Cross.Orders (fun _ _ => frame) := fun _ _ s => edges_frame s
  have e := Cross.Matrix.matrixComponent_eq B o P orders
  unfold PropositionA5
  rw [← e]
  intro n hn j hj w hw
  exact @published n hn j hj w hw

theorem originalCF_A5_of_printedEquation9AndIntegrals31
    (h : ∀ b m (s : Top b m),
      A.scalar (A.chart b m (printedCFDensity31 (frame s)) / A.τ ^ Fintype.card (Slot b m)) =
        B.scalar (B.chart b m (printedCFDensity31 (frame s)) / B.τ ^ Fintype.card (Slot b m)))
    (published : Seven (Grid.CFSource.B o k)
      (Cross.Matrix.matrixComponent B o P (fun _ _ => frame))) :
    PropositionA5 A o P :=
  originalCF_A5_of_printed_chart_integrals31 A B o P h
    (originalCF_publishedEq9AtFrame31 B o P published)

#print axioms originalCF_publishedEq9AtFrame31
#print axioms originalCF_A5_of_printedEquation9AndIntegrals31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Unsuspend
