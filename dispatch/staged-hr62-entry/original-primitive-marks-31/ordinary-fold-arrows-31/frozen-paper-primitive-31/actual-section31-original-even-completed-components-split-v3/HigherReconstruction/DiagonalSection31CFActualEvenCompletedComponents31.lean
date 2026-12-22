import HigherReconstruction.DiagonalSection31CFActualEvenCompletedDG31
import HigherReconstruction.DiagonalSection31CFChartEvenCompletedVertices31

/-! Actual printed completed E₀ Taylor comparison and its two graph
vertices, with exactly the named CF and DR hypotheses. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.DiscChart.Weight (Labels)
open Stokes.Configuration Stokes.Configuration.Unsuspend
universe z
variable {K : Type z} {k I : Type} [Field K] [LinearOrder K]
  [Field k] [CharZero k] [Fintype I] [DecidableEq I]

theorem printedCFActualEvenCompletedComponents31 (A : Star.Analytic K k)
    (o : Labels I) (P : Palette k I) {W : ℕ} (hW : 1 < W) (h3 : 3 < W)
    (hA5 : Stokes.Configuration.Unsuspend.PropositionA5 A o P)
    (dr : DR22 P o W) {f g : MvPowerSeries I k}
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3)
    (hg : g ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3) :
    Joined P .even (W:ℤ)
      (evenPoint P (((Cubic.selected A o P).geometry.family P).actual f))
      (evenPoint P (((Cubic.selected A o P).geometry.family P).actual g)) ↔
    Weight.Connected o W (Weight.source f) (Weight.source g) := by
  let C := Cubic.selected A o P
  have dg : (C.flow hW).DG C.labels :=
    printedCFActualEvenCompletedDG31 A o P hW hA5
  exact C.evenCompletedComponentsOfDG31 hW h3 dg dr hf hg

#print axioms printedCFActualEvenCompletedComponents31

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
