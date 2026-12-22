import HigherReconstruction.HHBarCharResidualIso
import HigherReconstruction.HHBarCharHyperChoice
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
namespace Layout
variable [CharZero k] (L : Layout B o) (ad : Adapted T b) (hb : Splits F b)

/-- The represented p₀-corner map in §3.1. This is an honest
ground-field dg morphism on all degrees of the ordinary algebra.
An adapted B₀ is used only in the definition of the already fixed
target projector; it contributes no resolution hypothesis. -/
def toCorner : Morphism (RingHom.id k) L.source (B.ordinaryP ad j₀).algebra :=
  Arrows.thenMap L.innerIso.arrow (L.projector.induced L.polarized.incl)

theorem toCorner_quasi : Quasi (L.toCorner ad).f :=
  Arrows.compose L.innerIso.arrow (L.projector.induced L.polarized.incl)
    L.innerIso.quasi (L.projector.quasi _ L.polarized.incl_quasi)

theorem formula (n : ℤ) (x : L.source.c.X n) :
    ((L.toCorner ad).f.app n x).val.val = B.project j₀ * x.val * B.project j₀ := by
  classical
  have c : B.project j₀ * x.val = x.val * B.project j₀ :=
    central B Finset.univ x.property.2
  change (L.pack n x).val.val = _
  rw [L.pack_value,mul_assoc,← c,← mul_assoc,B.idem]

def toPrimitive : Morphism (RingHom.id k) L.source
    (Upper.Endk (algebraMap k (DiagonalPowerBoxes.R k I)) (B.primitive hb)) :=
  Arrows.thenMap (L.toCorner ad) (B.paperIso hb ad).symm.arrow

theorem primitive_quasi : Quasi (L.toPrimitive ad hb).f :=
  Arrows.compose _ _ (L.toCorner_quasi ad) (B.paperIso hb ad).symm.quasi

#print axioms toCorner_quasi
#print axioms formula
#print axioms primitive_quasi
end Layout


end Residual
end Axis
end HigherReconstruction.Characteristic.K
