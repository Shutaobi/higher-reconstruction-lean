import HigherReconstruction.OddRoofDRSelected
import HigherReconstruction.OddRoofVertexQuotient

/-! The named DR consequence on the given completed series, stated
directly in the original polyvector path relation. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.DiscChart.Weight (Labels)
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {P : Palette k I} {o : Labels I} {W : ℕ}

theorem actualCFEvenSeriesQuotient31 (T : Series P W) (dr : DR22 P o W)
    (dg : T.DG o) (quasi : HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded.Cut.TailQuasi P W T.first) (x y : Left o W k) :
    Joined P .even (W:ℤ) (T.star x.val) (T.star y.val) ↔
      Weight.Connected o W x.val y.val := by
  have read : (sourceEq o W k).r x y ↔
      Quotient.mk (sourceEq o W k) x = Quotient.mk (sourceEq o W k) y :=
    ⟨fun h => Quotient.sound h,fun h => Quotient.exact h⟩
  exact (T.joined_iff dr dg quasi x y).trans (read.trans (Stage.Shift.component_iff x y))

#print axioms actualCFEvenSeriesQuotient31

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
