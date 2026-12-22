import HigherReconstruction.DiagonalSelectedTransportedContact
import HigherReconstruction.DiagonalSection31OriginalOrderedContactFromNamedDR31

/-! The two named D-R applications can be supplied on the original
printed axis labels before the countable subfield/embedding is chosen.
Restoration and scalar change preserve those labels and the parity
tag literally. The completed simplicial maps are the same maps, not
merely maps agreeing on vertices or on their finite cutoffs. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Split
open MvPowerSeries FormalDiagonalHessian Axis.Residual Axis.Residual.Small
open ContactDescent.Small ContactDescent.Small.Bridge
open Characteristic.K Characteristic.K.HExt.Unary Characteristic.K.HExt.Unary.Monomial
open OddRoof OddRoof.Taylor.Prism OddRoof.Taylor.Prism.LinearRoof
open LaurentRoof DiscChart.Weight PolyComparison PolyComparison.Flow
open ContactFormal.HKR.CF.Laurent.Angle Motion Motion.Stokes.Configuration
open ResidueDual.Node.Chart (fixedLabels)
open ResidueDual.Node.Chart.OneWidth
open Stage.Shift Stage.Shift.Homogeneous.Simplex
universe z
variable {k k₀ h l : Type} [Field k] [Field k₀] [Field h] [CharZero h]
    [Field l] [CharZero l] [CharZero k]
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    {K : Type z} [Field K] [LinearOrder K]
    (D : Split k I J)

/-- The selected actual full Taylor arrow, at the original residual
labels, with no choice of a coefficient field or of a new splitting. -/
def originalPrintedTaylorDROnAxes21 (μ : Star.Analytic K l) (scalar : l →+* h)
    (cf : Unsuspend.PropositionA5 μ (fixedLabels D.residual) (D.normalized.ordered l)) : Prop :=
  let P := D.normalized.ordered h
  let o := fixedLabels D.residual
  let A := μ.changeScalar scalar
  let T := (Cubic.selected A o P).flow (hW D.residual)
  let law : A5 A o P := Unsuspend.Scalar.measured_A5_change o scalar μ cf
  let cfg : Unsuspend.PropositionA5 A o P := (Unsuspend.dictionary A o P).mpr law
  let d := (Stage.Shift.dg_iff T o).mpr
    (printedCFActualEvenCompletedDG31 A o P (hW D.residual) cfg)
  Nonempty (DR.Simplicial.Inverse (nativeTaylorFlatMap31 o T d.1 d.2))

/-- Only the literal fixed-to-odd inclusion needs an inverse, and
only when the original chosen split has an odd factor. -/
def originalPrintedOddDROnAxes21 (h : Type) [Field h] [CharZero h] : Prop :=
  D.o.isSome = true →
    Nonempty (DR.Simplicial.Inverse
      (originalFixedToOddMCMap31 (D.normalized.ordered h) (width D.residual)))

theorem originalPrintedNamedDR_restore21 (μ : Star.Analytic K l) (scalar : l →+* h)
    (cf : Unsuspend.PropositionA5 μ (fixedLabels D.residual) (D.normalized.ordered l))
    (dTaylor : D.originalPrintedTaylorDROnAxes21 μ scalar cf)
    (dOdd : D.originalPrintedOddDROnAxes21 h)
    (f : k₀ →+* k) (ι : k₀ →+* h) (q : P k₀ I) (hq : MvPowerSeries.map f q = D.potential) :
    ((D.restored f q hq).change ι).normalized.OriginalSelectedTaylorDR31 μ scalar cf ∧
      ((D.restored f q hq).change ι).normalized.OriginalSelectedOddDR31 :=
  ⟨dTaylor,dOdd⟩

#print axioms originalPrintedTaylorDROnAxes21
#print axioms originalPrintedOddDROnAxes21
#print axioms originalPrintedNamedDR_restore21
end HigherReconstruction.Characteristic.K.HExt.Polar.Split
end
