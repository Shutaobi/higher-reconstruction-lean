import HigherReconstruction.HHBarMonoPeriod
import HigherReconstruction.HHBarRouteExtract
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

/-!
## Independent local markings, unmarked comparison in the middle

Keller §3.3 is used at exactly the following interface: given two local minimal
models, an *unmarked* degree-preserving coaugmented coalgebra chain isomorphism
between those two specific models. It can equivalently be supplied by a Taylor
array via Route.ofArray. In particular its images on u and q are unconstrained.
-/

namespace Node
variable [Fintype J] [DecidableEq J] (M : Node k I) (N : Node k J)

abbrev quantGrade (d : Bool) := Unfold.wt d M.src.g
abbrev modelGrade (d : Bool) := Unfold.wt d M.tgt.g

def localRoute (d : Bool) : Route (M.quantGrade d) (M.modelGrade d) (M.quant d) (M.model d) :=
  Route.ofArray (M.arrow d) (M.fg.grade d) (M.fg.bij d M.iso) (M.fg.chain M.mg M.rg d M.chain)

/-- The precise unmarked minimal-model isomorphism input. -/
abbrev Middle (d : Bool) :=
  Route (M.modelGrade d) (N.modelGrade d) (M.model d) (N.model d)

/-- Local comparison, then unmarked isomorphism, then inverse local comparison. -/
def conjugate {d : Bool} (E : M.Middle N d) :
    Route (M.quantGrade d) (N.quantGrade d) (M.quant d) (N.quant d) :=
  ((M.localRoute d).trans E).trans (N.localRoute d).symm

abbrev cmp {d : Bool} (E : M.Middle N d) := (M.conjugate N E).terms

theorem c_expands {d : Bool} (E : M.Middle N d) (x : Words k (M.src.S × ℤ)) :
    expand (M.cmp N E) x = (N.localRoute d).e.symm (E.e (expand (M.arrow d) x)) := by
  rw [cmp, Route.expansion]
  rfl

theorem c_conjugate {d : Bool} (E : M.Middle N d) :
    (expand (M.cmp N E)).comp (insertionBar (M.quantGrade d) (M.quant d)) =
      (insertionBar (N.quantGrade d) (N.quant d)).comp (expand (M.cmp N E)) :=
  (M.conjugate N E).array_chain

theorem evenInput (E : M.Middle N false) :
    Taylor.Input M.src.evenFrame N.src.evenFrame (M.cmp N E) (M.quant false) (N.quant false) :=
  ⟨M.src.to_even M.mmin, N.src.to_even N.mmin, (M.conjugate N E).bijective,
    (M.conjugate N E).graded, M.c_conjugate N E⟩

theorem oddInput (E : M.Middle N true) :
    Taylor.Input M.src.oddFrame N.src.oddFrame (M.cmp N E) (M.quant true) (N.quant true) :=
  ⟨M.src.to_odd M.mmin, N.src.to_odd N.mmin, (M.conjugate N E).bijective,
    (M.conjugate N E).graded, M.c_conjugate N E⟩

end Node

#print axioms Node.c_expands
#print axioms Node.c_conjugate
#print axioms Node.evenInput
#print axioms Node.oddInput
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K
