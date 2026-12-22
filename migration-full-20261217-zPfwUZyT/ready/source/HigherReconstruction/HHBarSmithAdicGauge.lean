import HigherReconstruction.HHBarSmithAdicSolve
import HigherReconstruction.HHBarSmithAdicTarget
import HigherReconstruction.HHBarSmithTailTransfer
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


open Axis Axis.Residual DiagonalEnriched
open HigherReconstruction.BarCoderivation (koszulSign)
open HigherReconstruction.BarTriangular (Letters Words word expand)
open HigherReconstruction.HHBarMap (unary unary_single)
open HigherReconstruction.Characteristic.Unfold (Parity Fiber Bucket)
namespace KoszulModel
variable {d : Bool} {x y : ordinary k I}
set_option maxRecDepth 3500
namespace SmithAdic
open scoped Classical
open SmithPi (reduce reduce_entry)
variable {t u v a : Plain k I} {m n p q : ℕ} {f g : P k I}
/-! Apply the m-adic correction to the concrete split matrix from
Smith §2.3, without assuming an intertwiner, projection, or filtration.
The listed source hypotheses are checked independently for (16). -/
variable [CharZero k]

theorem intertwiner (s : Splits F b) (d : Deep b) (h : Starts F t) :
    ∃ c : (Plain k I)ˣ, parity c.val = c.val ∧ reduce k I c.val = 1 ∧ c.val*t = smithD b*c.val :=
  Starts.solve (target s d) h

theorem gauge (s : Splits F b) (d : Deep b) (h : Starts F t) :
    ∃ u : Unary.Monomial.Tail.Gauge b t, reduce k I u.c.val = 1 := by
  obtain ⟨c,e,i,r⟩ := intertwiner s d h
  exact ⟨⟨c,e,r⟩,i⟩

theorem corrects (T : Unary.Monomial.Palette k I) {c : (Plain k I)ˣ}
    (e : reduce k I c.val = 1) : Unary.Monomial.Graph.Corrects T c := by
  intro i
  rw [e,Module.End.one_apply,sub_self]
  exact Submodule.zero_mem _

#print axioms intertwiner
#print axioms gauge
#print axioms corrects
end SmithAdic
end KoszulModel
end HExt
end HigherReconstruction.Characteristic.K
