import HigherReconstruction.HRMarkedCFPrintedWeight31
import HigherReconstruction.HRMarkedCFActualTopWeights31

/-! Reduce the selected CF A.5 identification to equality of the
literal normalized printed-angle integrals on top graphs. The real
published law is still an input; no analytic equality is postulated
inside the Lean proof. -/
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

theorem originalCF_A5_of_printed_chart_integrals31
    (h : ∀ b m (s : Top b m),
      A.scalar (A.chart b m (printedCFDensity31 (frame s)) / A.τ ^ Fintype.card (Slot b m)) =
        B.scalar (B.chart b m (printedCFDensity31 (frame s)) / B.τ ^ Fintype.card (Slot b m)))
    (published : PropositionA5 B o P) :
    PropositionA5 A o P := by
  have hw : ∀ b m (s : Top b m),
      (A.volumes b m).weight (frame s) = (B.volumes b m).weight (frame s) := by
    intro b m s
    exact (originalCFWeight_printed_chart31 A (frame s)).trans
      ((h b m s).trans (originalCFWeight_printed_chart31 B (frame s)).symm)
  unfold PropositionA5 at published ⊢
  rw [originalCF_component_eq_of_topWeights31 A B o P hw]
  intro n hn j hj w hv
  exact @published n hn j hj w hv

#print axioms originalCF_A5_of_printed_chart_integrals31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Unsuspend
