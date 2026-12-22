import HigherReconstruction.HHBarAtOneLocal
noncomputable section
namespace HigherReconstruction.Characteristic.K
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone
open FormalCoordinateErasure FormalSeriesPartial DiagonalRegularCoefficients
open Axis.Hyper
namespace HExt

universe u v w
variable {k : Type u} {I : Type v} {J : Type w} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I} {F : P k I} {n p q : ℤ}
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 125000
set_option linter.unusedSectionVars false
variable {R : Type*} [CommRing R]

open Intrinsic
namespace Unary
universe w'
variable {X Y : Type*} [Ring X] [Ring Y] [Module k X] [Module k Y]
    {a b c : ℕ} {x y z : X}
set_option linter.unusedSectionVars false

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
open HigherReconstruction.Characteristic.Unfold
namespace Monomial
variable [CharZero k]

/-! The comparison given a literal unmarked dg zigzag. The only
minimal-model uniqueness statement is the explicitly named input.
Source T and target T' need not have matched period coordinates. -/
namespace Graph.SourceData
variable {I' : Type v} [Fintype I'] [DecidableEq I']
    {b : I → MvPowerSeries I k} {b' : I' → MvPowerSeries I' k}
    (X : SourceData k I) (Y : SourceData k I') {d : Bool}

abbrev Comparison (d : Bool) := Route (X.weights d) (Y.weights d) (X.unfolded d) (Y.unfolded d)

theorem through_matrices (sx : X.Square) (sy : Y.Square)
    (U : KoszulModel.ToKoszul b X.T.g X.right) (V : KoszulModel.ToKoszul b' Y.T.g Y.right)
    (z : PointRecovery.Morita.Zigzag (HExt.model b d) (HExt.model b' d))
    (ku : KoszulModel.Uniqueness k I I' d) :
    Nonempty (X.Comparison Y d) :=
  ku (X.directMinimal U sx d) (Y.directMinimal V sy d) z

theorem through_smith (sx : X.Square) (sy : Y.Square) (hx : Splits X.h b) (hy : Splits Y.h b')
    (x : LocalSmith X.T X.h b) (y : LocalSmith Y.T Y.h b')
    (z : PointRecovery.Morita.Zigzag (HExt.model b d) (HExt.model b' d))
    (ku : KoszulModel.Uniqueness k I I' d) :
    Nonempty (X.Comparison Y d) :=
  X.through_matrices Y sx sy (X.localArrow sx hx x) (Y.localArrow sy hy y) z ku

theorem even_input (c : X.Comparison Y false) :
    Taylor.Input X.T.evenFrame Y.T.evenFrame c.terms (X.unfolded false) (Y.unfolded false) :=
  ⟨X.T.to_even X.N.minimal,Y.T.to_even Y.N.minimal,c.bijective,c.graded,c.array_chain⟩

theorem odd_input (c : X.Comparison Y true) :
    Taylor.Input X.T.oddFrame Y.T.oddFrame c.terms (X.unfolded true) (Y.unfolded true) :=
  ⟨X.T.to_odd X.N.minimal,Y.T.to_odd Y.N.minimal,c.bijective,c.graded,c.array_chain⟩

theorem signed_normalization (c : X.Comparison Y true) :
    let a := X.odd_input Y c
    let L := a.odd.toStrict
    let T := X.T.oddFrame
    let S := Y.T.oddFrame
    let f := Taylor.adjusted T S c.terms L
    let t := Taylor.transfer (Taylor.linear T S L) (Y.unfolded true)
    let u := lambda L
    L.e.symm (Clifford.Q k I') = (u⁻¹).val • Clifford.Q k I ∧
    L.e.symm (Clifford.base (U k I')) = ((u⁻¹).val)^2 • Clifford.base (U k I) ∧
    Taylor.Input T T f (X.unfolded true) t ∧ Function.Bijective (expand f) ∧
    ∀ i j, f [i] j - (Finsupp.single i (1:k)) j ≠ 0 → T.e i < T.e j := by
  obtain ⟨_,_,_,_,h₁,h₂,i,j,_,v,_⟩ := (X.odd_input Y c).odd_bar
  exact ⟨h₁,h₂,i,j,v⟩

end Graph.SourceData

#print axioms Graph.SourceData.through_matrices
#print axioms Graph.SourceData.through_smith
#print axioms Graph.SourceData.even_input
#print axioms Graph.SourceData.odd_input
#print axioms Graph.SourceData.signed_normalization
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K
