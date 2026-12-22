import HigherReconstruction.HHBarCharResidualCorner
import HigherReconstruction.HHBarCharResidualModels
noncomputable section
namespace HigherReconstruction.Characteristic.K
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary

universe u v w
variable {k : Type u} {I : Type v} {J : Type w} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I}
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
variable {F : P k I} {n : ℤ}
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 125000
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone
variable {T : Finset I}
open FormalCoordinateErasure FormalSeriesPartial

open DiagonalRegularCoefficients
namespace Axis

variable {S U : Finset I} {i : I} {x y : ordinary k I} {p q : ℤ}

namespace Residual
open Hyper
variable {a r s t : I}
set_option linter.unusedSectionVars false

open ExteriorCoordinates

variable {g : I → Option I}

variable {y w : J → I} {o : Option I}
variable [Fintype J] {B : Blocks T b y w}
local notation "j₀" => (fun _ : J => false)

open Characteristic.Corner
variable [CharZero k]

namespace Layout
section Even
variable (L : Layout B none) (ad : Adapted T b) (hb : Splits F b)

def evenArrow : Morphism (RingHom.id k) L.evenModel (B.ordinaryP ad j₀).algebra :=
  Arrows.thenMap L.evenIso.arrow (L.toCorner ad)

theorem even_quasi : Quasi (L.evenArrow ad).f :=
  Arrows.compose _ _ L.evenIso.quasi (L.toCorner_quasi ad)

theorem even_value (x : L.evenModel.c.X n) :
    ((L.evenArrow ad).f.app n x).val.val = B.project j₀ * x.val * B.project j₀ :=
  L.formula ad n (L.evenIso.eq n x)

theorem even_primitive :
    Quasi (Arrows.thenMap L.evenIso.arrow (L.toPrimitive ad hb)).f :=
  Arrows.compose _ _ L.evenIso.quasi (L.primitive_quasi ad hb)

end Even

section Odd
variable (L : Layout B (some i)) {α : k} (h : α*α = -1) (ad : Adapted T b) (hb : Splits F b)

def oddArrow : Morphism (RingHom.id k) (L.oddModel h) (B.ordinaryP ad j₀).algebra :=
  Arrows.thenMap (L.oddIso h).arrow (L.toCorner ad)

theorem odd_quasi : Quasi (L.oddArrow h ad).f :=
  Arrows.compose _ _ (L.oddIso h).quasi (L.toCorner_quasi ad)

theorem odd_value (x : (L.oddModel h).c.X n) :
    ((L.oddArrow h ad).f.app n x).val.val =
      B.project j₀ * (x.1.val + x.2.val * generator α i) * B.project j₀ :=
  L.formula ad n ((L.oddIso h).eq n x)

theorem odd_primitive :
    Quasi (Arrows.thenMap (L.oddIso h).arrow (L.toPrimitive ad hb)).f :=
  Arrows.compose _ _ (L.oddIso h).quasi (L.primitive_quasi ad hb)
end Odd

#print axioms even_quasi
#print axioms even_value
#print axioms even_primitive
#print axioms odd_quasi
#print axioms odd_value
#print axioms odd_primitive
end Layout


end Residual
end Axis
end HigherReconstruction.Characteristic.K
