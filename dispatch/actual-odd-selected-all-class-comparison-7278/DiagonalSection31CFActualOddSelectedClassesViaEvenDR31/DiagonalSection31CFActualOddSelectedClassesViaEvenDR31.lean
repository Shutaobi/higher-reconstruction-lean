import HigherReconstruction.DiagonalSection31CFActualFixedTaylorOddComponentsOfEvenRead31
import HigherReconstruction.DiagonalSection31CFActualEvenCompletedStarComparison31
import HigherReconstruction.DiagonalSection31CFActualEvenCompletedDG31

/-! The selected literal odd factorial-star map induces an actual
component equivalence on every positive vertex. Both strict legs and
the even comparison use just the frozen named simplicial input, with
the actual even/odd complete read. This does not assert universal odd
DR or supply the simplicial theorem itself. -/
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

theorem printedCFActualOddSelectedClassesViaEvenDR31 (A : Star.Analytic K k)
    (o : Labels I) (P : Palette k I) {W : ℕ} (hW : 1 < W)
    (hA5 : Unsuspend.PropositionA5 A o P) (dr : Stage.Shift.DR.Simplicial.Equivalences k I) :
    let T := Grid.printedCFFixedCompletedTaylorData31 A o P hW hA5
    ∃ E : Quotient (sourceEq o W k) ≃ Quotient (Grid.oddTaylorTargetEq31 P W),
      ∀ x : Left o W k, E (Quotient.mk _ x) =
        Quotient.mk _ ⟨T.star x.val ((Weight.point_iff o x.val).mp x.property).1,T.oddStarMC31 x⟩ := by
  dsimp only
  let C := Cubic.selected A o P
  let T := Grid.printedCFFixedCompletedTaylorData31 A o P hW hA5
  have g : (C.flow hW).DG o := printedCFActualEvenCompletedDG31 A o P hW hA5
  exact T.oddComponentsOfEvenRead31 (C.flow hW) g (C.quasi hW)
    (Stage.Shift.DR.Simplicial.consequence dr)
    (fun x => printedCFActualEvenCompletedStarComparison31 A o P hW hA5 x.val
      ((Weight.point_iff o x.val).mp x.property).1)

#print axioms printedCFActualOddSelectedClassesViaEvenDR31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
