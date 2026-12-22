import HigherReconstruction.DiagonalSection31CFActualOddCompletedTaylorDR22Input31
import HigherReconstruction.OddRoofDRLow

/-! The exact old literal odd quotient uses the original polynomial
ArrayEdge only. Reuse the actual endpoint recognition on this side. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.DiscChart.Weight (Labels)
open Stage.Shift.DR
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {P : Palette k I} {o : Labels I} {W : ℕ}

theorem oddTaylorTargetLinked31 (x y : OddTaylorRight31 P W) :
    (oddTaylorTargetEq31 P W).r x y ↔ (arrays P .odd (W:ℤ)).Linked x y :=
  ⟨fun h => Stage.Shift.DR.rise h x.property y.property,fun h => Stage.Shift.DR.drop h⟩

#print axioms oddTaylorTargetLinked31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid
