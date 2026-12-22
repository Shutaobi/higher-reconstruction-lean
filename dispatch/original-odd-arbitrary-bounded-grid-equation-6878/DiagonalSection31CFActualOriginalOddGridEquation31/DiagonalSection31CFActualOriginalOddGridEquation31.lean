import HigherReconstruction.DiagonalSection31CFActualOriginalOddGridOnAtoms31
import HigherReconstruction.DiagonalSection31CFActualFixedGridDefectDensity31

/-! The genuine odd Laurent continuation of the frozen original CF
table obeys its untruncated mixed identities on all positive
homogeneous source inputs, not just key monomials. The stated external
A.5 input is still the EVEN A.5 on the same actual real chart. -/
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



theorem printedCFOriginalOddGridEquation31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) {W n : ℕ} (hW : 1 < W)
    (h : Stokes.Configuration.Unsuspend.PropositionA5 A o P)
    (x : Fin n → Letter k I) {r : ℤ} (hb : Bound W r (List.ofFn x)) :
    Grid.fixedRaw31 hW (printedCFOriginalGridTable31 A o P true) o x = 0 :=
  Grid.fixedRawDensity31 hW o (printedCFOriginalOddGridGuard31 A o P W)
    (fun j hj => printedCFOriginalOddGridOnAtoms31 A o P hW h j hj) x hb

#print axioms printedCFOriginalOddGridEquation31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
