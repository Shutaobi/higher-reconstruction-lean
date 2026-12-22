import HigherReconstruction.HHAngularGraphAnalytic
import HigherReconstruction.DiagonalSection31CFEvenSeriesQuotient31

/-! Apply the exact completed-series comparison to its two actual
cubic chart vertices, on the same geometry and weight truncation. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.DiscChart.Weight (Labels)
universe z
variable {K : Type z} {k I : Type} [Field K] [LinearOrder K]
  [Field k] [CharZero k] [Fintype I] [DecidableEq I]

theorem Charts.evenCompletedComponentsOfDG31 {P : Palette k I}
    (C : Charts K P) {W : ℕ} (hW : 1 < W) (h3 : 3 < W)
    (dg : (C.flow hW).DG C.labels) (dr : DR22 P C.labels W)
    {f g : MvPowerSeries I k}
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3)
    (hg : g ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3) :
    Joined P .even (W:ℤ)
      (evenPoint P ((C.geometry.family P).actual f))
      (evenPoint P ((C.geometry.family P).actual g)) ↔
    Weight.Connected C.labels W (Weight.source f) (Weight.source g) := by
  let x : Left C.labels W k := ⟨Weight.source f,Weight.source_point C.labels h3 hf⟩
  let y : Left C.labels W k := ⟨Weight.source g,Weight.source_point C.labels h3 hg⟩
  have vf : (C.flow hW).star (Weight.source f) =
      evenPoint P ((C.geometry.family P).actual f) := C.vertex hW hf h3
  have vg : (C.flow hW).star (Weight.source g) =
      evenPoint P ((C.geometry.family P).actual g) := C.vertex hW hg h3
  rw [← vf,← vg]
  exact actualCFEvenSeriesQuotient31 (C.flow hW) dr dg (C.quasi hW) x y

#print axioms Charts.evenCompletedComponentsOfDG31

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
