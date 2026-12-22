import HigherReconstruction.HHAngularCFDictionary

/-! Exact original completed even Taylor identities from Eq. (7) on the
same polynomial chart integrals of Eq. (9). The input is not a DG law. -/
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

theorem printedCFActualEvenCompletedDG31 (A : Star.Analytic K k)
    (o : Labels I) (P : Palette k I) {W : ℕ} (hW : 1 < W)
    (hA5 : Stokes.Configuration.Unsuspend.PropositionA5 A o P) :
    ((Cubic.selected A o P).flow hW).DG o :=
  Unsuspend.all_dg hA5 hW

#print axioms printedCFActualEvenCompletedDG31

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
