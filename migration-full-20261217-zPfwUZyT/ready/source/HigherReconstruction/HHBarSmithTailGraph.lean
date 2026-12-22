import HigherReconstruction.HHBarSmithTailApplication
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

/-! Exact source-level composition. The two independent Smith inputs
are only about the concrete Taylor sums and the concrete comparison of
squifferentials. No extra choice of a right superfiltered deformation,
no quasi premise, no comparison with a marked period. -/
namespace Graph.SourceData
open Tail
variable {I' : Type v} [Fintype I'] [DecidableEq I']
    {b : I → MvPowerSeries I k} {b' : I' → MvPowerSeries I' k}
    (X : SourceData k I) (Y : SourceData k I') {d : Bool}

theorem through_sums (sx : X.Square) (sy : Y.Square) (hx : Splits X.h b)
    (hy : Splits Y.h b') (x : Tail.Smith33 X.T X.h) (y : Tail.Smith33 Y.T Y.h)
    (u : Tail.Smith35 X.T X.h b) (v : Tail.Smith35 Y.T Y.h b')
    (z : PointRecovery.Morita.Zigzag (HExt.model b d) (HExt.model b' d))
    (ku : KoszulModel.Uniqueness k I I' d) :
    Nonempty (X.Comparison Y d) :=
  X.through_origin Y sx sy hx hy (Tail.actual x u) (Tail.actual y v) z ku

theorem through_explicit (sx : X.Square) (sy : Y.Square) (hx : Splits X.h b)
    (hy : Splits Y.h b') (x : Equation X.T X.right) (y : Equation Y.T Y.right)
    (u : Gauge b (squifferential X.T X.right))
    (v : Gauge b' (squifferential Y.T Y.right))
    (i : Corrects X.T u.c) (j : Corrects Y.T v.c)
    (z : PointRecovery.Morita.Zigzag (HExt.model b d) (HExt.model b' d))
    (ku : KoszulModel.Uniqueness k I I' d) :
    Nonempty (X.Comparison Y d) :=
  X.through_matrices Y sx sy
    ⟨u.direct x,actual_quasi x u i (X.compatible hx).1 (X.valid sx).2.1.minimal⟩
    ⟨v.direct y,actual_quasi y v j (Y.compatible hy).1 (Y.valid sy).2.1.minimal⟩ z ku

theorem right_word (sx : X.Square) (hx : Splits X.h b)
    (x : Equation X.T X.right) (u : Gauge b (squifferential X.T X.right))
    (i : Corrects X.T u.c) (d : Bool) (w : List (X.T.S × ℤ)) :
    let f : KoszulModel.ToKoszul b X.T.g X.right :=
      ⟨u.direct x,actual_quasi x u i (X.compatible hx).1 (X.valid sx).2.1.minimal⟩
    KoszulModel.matrices k I (Unfold.forget ((X.directMinimal f sx d).arrow.f w)) =
      koszulSign k (Unfold.cross d X.T.g w) •
        (u.c.val * phi X.T X.right (w.map Prod.fst) * (u.c⁻¹).val) := by
  intro f
  exact X.direct_projection f sx d w

end Graph.SourceData
#print axioms Graph.SourceData.through_sums
#print axioms Graph.SourceData.through_explicit
#print axioms Graph.SourceData.right_word
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K
