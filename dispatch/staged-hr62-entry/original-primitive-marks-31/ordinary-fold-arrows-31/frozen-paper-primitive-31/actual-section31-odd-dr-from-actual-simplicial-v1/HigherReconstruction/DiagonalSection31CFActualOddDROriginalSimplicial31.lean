import HigherReconstruction.DiagonalSection31CFActualFixedTaylorVertexMC31
import HigherReconstruction.DiagonalSection31CFActualOddCompletedTaylorDR22Input31
import HigherReconstruction.OddRoofDRRecognition

/-! The frozen DR simplicial presentation applied to the actual
nonlinear completed E₁ Taylor map. Only the named simplicial
equivalence remains a premise: the source and target words, the
filtered hypotheses and the actual MC vertex map are fixed. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.DiscChart.Weight (Labels)
open Stage.Shift.DR
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {P : Palette k I} {o : Labels I} {W : ℕ}

/-- This subtype map is the actual DR (2.11) vertex, with the MC proof
coming from the original fixed Taylor identity, not the external input. -/
def FixedCompletedTaylorData31.oddPush31 (T : FixedCompletedTaylorData31 P o W) :
    (weighted k o W).V → (arrays P .odd (W:ℤ)).V :=
  fun x => ⟨T.star x.val ((Weight.point_iff o x.val).mp x.property).1,T.oddStarMC31 x⟩

/-- The nonlinear odd instance of DR 2.2, with (2.11) on the actual
vertices and comparison with the actual 0/1 polynomial shells. This
does not assume any conclusion about the quotient by MC paths. -/
def DR22ActualOddSimplicialInput31 (P : Palette k I) (o : Labels I) (W : ℕ) : Prop :=
  Weight.Filtered k o W → FilteredLie P .odd (W:ℤ) →
  ∀ (T : FixedCompletedTaylorData31 P o W),
    OddFirstQuasi31 P W (fun p x => T.U [(p,x)]) →
    Nonempty (Simplicial.Witness (S:=weighted k o W) (T:=arrays P .odd (W:ℤ)) T.oddPush31)

#print axioms FixedCompletedTaylorData31.oddPush31
#print axioms DR22ActualOddSimplicialInput31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid
