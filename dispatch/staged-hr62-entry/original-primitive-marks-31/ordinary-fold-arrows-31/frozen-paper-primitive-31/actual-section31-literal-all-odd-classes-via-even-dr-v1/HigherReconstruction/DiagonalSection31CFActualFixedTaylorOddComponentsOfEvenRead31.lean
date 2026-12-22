import HigherReconstruction.DiagonalSection31CFActualFixedTaylorClassPasting31
import HigherReconstruction.DiagonalSection31CFActualFixedTaylorVertexMC31

/-! The actual fixed Taylor vertex and the original even vertex give
one literal odd component equivalence if their two stars agree under
restriction. No nonlinear odd DR hypothesis is assumed here. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor (restrict)
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.DiscChart.Weight (Labels)
open Stage.Shift.DR
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {P : Palette k I} {o : Labels I} {W : ℕ}

theorem FixedCompletedTaylorData31.oddComponentsOfEvenRead31
    (T : FixedCompletedTaylorData31 P o W) (S : Series P W)
    (g : S.DG o)
    (q : HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded.Cut.TailQuasi P W S.first)
    (dr : SimplicialInput k I)
    (read : ∀ x : Left o W k,
      restrict P (T.star x.val ((Weight.point_iff o x.val).mp x.property).1) = S.star x.val) :
    ∃ E : Quotient (sourceEq o W k) ≃ Quotient (oddTaylorTargetEq31 P W),
      ∀ x : Left o W k, E (Quotient.mk _ x) =
        Quotient.mk _ ⟨T.star x.val ((Weight.point_iff o x.val).mp x.property).1,T.oddStarMC31 x⟩ := by
  let X : Left o W k → FixedTaylorRight31 P W :=
    fun x => ⟨T.star x.val ((Weight.point_iff o x.val).mp x.property).1,T.fixedStarMC31 x⟩
  let Y : Left o W k → Right P W := S.starRight g
  obtain ⟨G,hG⟩ := S.star_classes (taylor_input dr P o W) g q
  obtain ⟨E,hE⟩ := fixedTaylorReadOddClasses31 dr G X Y hG read
  exact ⟨E,fun x => hE x⟩

#print axioms FixedCompletedTaylorData31.oddComponentsOfEvenRead31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid
