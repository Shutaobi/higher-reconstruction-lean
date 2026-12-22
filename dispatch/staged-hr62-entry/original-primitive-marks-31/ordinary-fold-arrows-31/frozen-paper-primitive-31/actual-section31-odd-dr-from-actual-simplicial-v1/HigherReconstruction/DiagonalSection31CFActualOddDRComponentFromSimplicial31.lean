import HigherReconstruction.DiagonalSection31CFActualOddDROriginalSimplicial31

/-! Pass the exact nonlinear odd simplicial DR witness to its effect
on components using the frozen typed edge realizations. No separate
Mc condition or component identity is an input. -/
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
  ⟨fun h => rise h x.property y.property,fun h => drop h⟩

theorem actualOddDR22FromSimplicial31 (dr : DR22ActualOddSimplicialInput31 P o W) :
    DR22ActualOddInput31 P o W := by
  intro source target T hFirst
  obtain ⟨Z⟩ := dr source target T hFirst
  obtain ⟨R⟩ := Simplicial.realize Z.source Z.target Z.arrow Z.equivalence T.oddPush31 Z.vertex
  obtain ⟨D,e⟩ := Sketch.induced R (sourceEq o W k) (oddTaylorTargetEq31 P W)
    weighted_iff oddTaylorTargetLinked31
  exact ⟨D, fun x => ⟨T.oddStarMC31 x,e x⟩⟩

#print axioms oddTaylorTargetLinked31
#print axioms actualOddDR22FromSimplicial31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid
