import HigherReconstruction.DiagonalSection31CFActualOriginalOddFirstClosed31
import HigherReconstruction.DiagonalSection31CFActualOriginalOddGridRestrict31
import HigherReconstruction.DiagonalSection31CFActualGradedFirstQuasi31
import HigherReconstruction.HHAngularGraphAnalytic

/-! The genuine first odd Taylor on all of the original weighted
cochain complex, not its polynomial atom restriction. The closure
comes from the actual unary identity; the existing even quasi is
consumed via the literal projected first equality. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.OddRoof.Taylor.Prism (E Arrays)
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.OddRoof.DiscChart.Weight (Key Labels)
open Stokes.Configuration Stokes.Configuration.Unsuspend
universe z
variable {K : Type z} {k I : Type} [Field K] [LinearOrder K]
  [Field k] [CharZero k] [Fintype I] [DecidableEq I]


open scoped BigOperators



open HigherReconstruction.OddRoof.Taylor (restrict)

theorem printedCFOriginalOddFirstQuasi31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) {W : ℕ} (hW : 1 < W)
    (h : Stokes.Configuration.Unsuspend.PropositionA5 A o P) :
    Grid.FixedFirstQuasi31 P W (fun p x =>
      Grid.extend hW (printedCFOriginalGridTable31 A o P true) [(p,x)]) := by
  refine Grid.fixedFirstQuasiOfLiteral31
    (V:=((Cubic.selected A o P).flow hW).first) ?_ ?_ ((Cubic.selected A o P).quasi hW)
  · exact fun hr hx => printedCFOriginalOddFirstClosed31 A o P hW h hr hx
  · intro p x
    exact printedCFOriginalOddGridExtendRestrict31 A o P hW [(p,x)]

#print axioms printedCFOriginalOddFirstQuasi31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
