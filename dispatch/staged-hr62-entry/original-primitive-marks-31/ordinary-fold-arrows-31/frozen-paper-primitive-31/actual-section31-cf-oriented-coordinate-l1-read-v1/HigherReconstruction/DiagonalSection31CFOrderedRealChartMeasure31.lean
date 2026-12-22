import HigherReconstruction.DiagonalSection31CFOrderedSlotIndex31
import HigherReconstruction.DiagonalSection31ActualRealChartDomain31
import HigherReconstruction.DiagonalSection31ActualRealPrintedA8Weight31

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open MeasureTheory
open Motion.Stokes.Configuration (cf31OrderedSlotEquiv)

/-- Exact coordinate read in printed order and its official product
Lebesgue measure; the order is the previously checked position order. -/
def cf31OrderedChartRead (b n : ℕ) : Chart ℝ b n ≃ᵐ (Fin (2*b+n) → ℝ) :=
  MeasurableEquiv.piCongrLeft (fun _ : Fin (2*b+n) => ℝ) (cf31OrderedSlotEquiv b n)

theorem cf31OrderedChartRead_apply (b n : ℕ) (x : Chart ℝ b n) (s : Slot b n) :
    cf31OrderedChartRead b n x (cf31OrderedSlotEquiv b n s) = x s :=
  MeasurableEquiv.piCongrLeft_apply_apply (cf31OrderedSlotEquiv b n)
    (β := fun _ : Fin (2*b+n) => ℝ) x s

theorem cf31OrderedChartRead_preserving (b n : ℕ) :
    MeasurePreserving (cf31OrderedChartRead b n) (actualRealSlotVolume31 b n)
      (RealGround.groundProduct (2*b+n)) :=
  measurePreserving_piCongrLeft (fun _ : Fin (2*b+n) => (volume : MeasureTheory.Measure ℝ))
    (cf31OrderedSlotEquiv b n)

#print axioms cf31OrderedChartRead_apply
#print axioms cf31OrderedChartRead_preserving
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
