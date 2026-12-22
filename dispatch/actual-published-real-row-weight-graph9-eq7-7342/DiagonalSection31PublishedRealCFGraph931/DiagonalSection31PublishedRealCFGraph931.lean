import HigherReconstruction.DiagonalSection31ActualRealPrintedA8Weight31
import HigherReconstruction.HHAngularCFMatrixFormula

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix
open MeasureTheory
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.OddRoof.DiscChart
open PolyComparison.Flow Grid.CFSource
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I] {b m : ℕ}

/-- The published (9) summand with the literal real A.8 edge forms.
Only the coefficient is written out: the exact checked signed word
operator is unchanged. -/
def publishedRealCFGraph9_31 (o : Weight.Labels I) (P : Palette ℝ I)
    (j : Fin (b+1) → Weight.Key I) (w : Fin m → E P) (G : Graph b m) : Exterior ℝ I :=
  (((∫ x : OpenChart ℝ b m, printedCFPerEdgeNormalizedDensity31 (2 * Real.pi) G x
      ∂(Star.actualRealChartVolume31 b m)) * Weight.χ ℝ (sign9 j m))) •
      finish (Relabel.project o) (iterate o G (degrees j w) (reverseSlots b m) (start o P j w))

theorem publishedRealCFGraph9_eq31 (o : Weight.Labels I) (P : Palette ℝ I)
    (j : Fin (b+1) → Weight.Key I) (w : Fin m → E P) (G : Graph b m) :
    publishedRealCFGraph9_31 o P j w G = graph9 Star.actualRealAnalytic31 o P j w G := by
  unfold publishedRealCFGraph9_31 graph9
  rw [Star.actualRealAnalytic_printedA8Weight31]

#print axioms publishedRealCFGraph9_eq31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix
end
