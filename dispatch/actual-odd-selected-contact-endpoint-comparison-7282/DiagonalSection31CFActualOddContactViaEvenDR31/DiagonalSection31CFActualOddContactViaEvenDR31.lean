import HigherReconstruction.DiagonalSection31CFActualOddSelectedComponentsViaEvenDR31
import HigherReconstruction.OddRoofPolyContact

/-! The original pure residual contact conclusion using the same
literal odd vertex, with one named DR simplicial family sufficient
for both strict legs and the original even Taylor morphism. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow
open HigherReconstruction.OddRoof.DiscChart.Weight (Labels)
open Stokes.Configuration Stokes.Configuration.Unsuspend
universe z
variable {K : Type z} {k I J : Type} [Field K] [LinearOrder K]
  [Field k] [CharZero k] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem printedCFActualOddContactViaEvenDR31 (A : Star.Analytic K k)
    (o : Labels I) (P : Palette k I) {W : ℕ}
    (large : 3*((Fintype.card I:ℤ)+1) < (W:ℤ))
    (L : Unary.Strict (Unary.evenWeights k I) (Unary.evenWeights k J))
    (hA5 : Unsuspend.PropositionA5 A o P)
    (dr : Stage.Shift.DR.Simplicial.Equivalences k I) {f : MvPowerSeries I k} {g : MvPowerSeries J k}
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3)
    (hg : g ∈ IsLocalRing.maximalIdeal (MvPowerSeries J k)^3)
    (path : Joined P .odd (W:ℤ)
      (oddPoint P (((Cubic.selected A o P).geometry.family P).actual f))
      (oddPoint P (((Cubic.selected A o P).geometry.family P).actual (HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.normalized L g)))) :
    Polar.Contact f g := by
  have h3 : 3 < W := by omega
  have hW : 1 < W := by omega
  exact HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.manuscript_contact L (o:=o) (W:=W) hW
    ((printedCFActualOddSelectedComponentsViaEvenDR31 A o P hW h3 hA5 dr
      hf (HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.normalized_order L hg)).mp path)

#print axioms printedCFActualOddContactViaEvenDR31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
