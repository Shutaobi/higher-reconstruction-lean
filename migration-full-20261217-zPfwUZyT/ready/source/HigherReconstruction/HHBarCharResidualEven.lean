import HigherReconstruction.HHBarCharResidualMatch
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
open Small

namespace Layout

abbrev simple (b : I → P k I) (y w : J → I) (o : Option I) :=
  residualB (axes y w o) b

variable [CharZero k] (L : Layout B none) (ad : Adapted T b) (hb : Splits F b)

def fromOrdinary : Iso (ordinaryAlgebra (simple b y w none)) L.evenModel where
  eq n := intoBody (axes y w none) (simple b y w none) n
  one := Subtype.ext (by
    have e : L.evenModel.u.val = 1 :=
      congrArg (fun u : L.source.c.X 0 => u.val) L.evenIso.one
    exact (into_one _ _).trans e.symm)
  mul h x z := Subtype.ext ((into_mul _ _ h x z).trans
    (L.even_m h (intoBody _ _ _ x) (intoBody _ _ _ z)).symm)
  d n x := Subtype.ext ((L.even_d (intoBody _ _ n x)).trans
    (into_d (axes y w none) b x).symm)

def ordinaryCorner : Morphism (RingHom.id k) (ordinaryAlgebra (simple b y w none))
    (B.ordinaryP ad j₀).algebra :=
  Arrows.thenMap L.fromOrdinary.arrow (L.evenArrow ad)

theorem ordinaryCorner_value (x : (ordinaryK (simple b y w none)).X n) :
    ((L.ordinaryCorner ad).f.app n x).val.val =
      B.project j₀ * (intoBody (axes y w none) (simple b y w none) n x).val * B.project j₀ :=
  L.even_value ad (L.fromOrdinary.eq n x)

theorem ordinaryCorner_quasi : Quasi (L.ordinaryCorner ad).f :=
  Arrows.compose _ _ L.fromOrdinary.quasi (L.even_quasi ad)

def ordinaryPrimitive : Morphism (RingHom.id k) (ordinaryAlgebra (simple b y w none))
    (Upper.Endk (algebraMap k (DiagonalPowerBoxes.R k I)) (B.primitive hb)) :=
  Arrows.thenMap L.fromOrdinary.arrow (Arrows.thenMap L.evenIso.arrow (L.toPrimitive ad hb))

theorem ordinaryPrimitive_quasi : Quasi (L.ordinaryPrimitive ad hb).f :=
  Arrows.compose _ _ L.fromOrdinary.quasi (L.even_primitive ad hb)

#print axioms fromOrdinary
#print axioms ordinaryCorner_quasi
#print axioms ordinaryPrimitive_quasi
end Layout


end Residual
end Axis
end HigherReconstruction.Characteristic.K
