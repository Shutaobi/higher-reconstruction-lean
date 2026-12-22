import HigherReconstruction.HHBarCharHyperComparison
import HigherReconstruction.HHBarCharHyperSplit
import HigherReconstruction.HHBarCharDGCornerComp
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

namespace Hyper
variable {a r s t : I}
set_option linter.unusedSectionVars false

open DiagonalPowerBoxes PointRecovery ExteriorCoordinates

/-! The primitive objects have endomorphism dg algebras *equal
up to explicit strict dg isomorphisms* to the corners. Their
comparison is via the same reduced corner for every scalar t. -/
open Characteristic.Corner

namespace Blocks
variable {y w : J → I} (B : Blocks T b y w)

variable [Fintype J] [CharZero k] (hb : Splits F b) (ad : Adapted T b)
    (M : Omission T b) (t : k)

def primitiveIso : Iso
    (Upper.Endk (algebraMap k (R k I)) (B.primitive hb))
    (B.ordinaryP ad (fun _ => true)).algebra :=
  (B.ordinarySplit hb).realize (Differential.ordinaryIso hb) (B.ordinaryP ad (fun _ => true))
    (Subtype.ext (B.ordinary_proj hb).symm)

def primitiveTwistIso : Iso
    (Upper.Endk (algebraMap k (R k I)) (B.primitiveTwist hb M t))
    (B.twistedP M t (fun _ => true)).algebra :=
  (B.twistedSplit hb M t).realize (Differential.twistIso hb M t) (B.twistedP M t (fun _ => true))
    (Subtype.ext (B.twisted_proj hb M t).symm)

def fromReduced : Morphism (RingHom.id k) (B.reduced ad (fun _ => true)).algebra
    (Upper.Endk (algebraMap k (R k I)) (B.primitive hb)) :=
  Arrows.thenMap (B.toOrdinary ad (fun _ => true)) (B.primitiveIso hb ad).symm.arrow

def fromReducedTwist : Morphism (RingHom.id k) (B.reduced M.ad (fun _ => true)).algebra
    (Upper.Endk (algebraMap k (R k I)) (B.primitiveTwist hb M t)) :=
  Arrows.thenMap (B.toTwist M t (fun _ => true)) (B.primitiveTwistIso hb M t).symm.arrow

theorem primitive_iso_quasi : Quasi (B.primitiveIso hb ad).arrow.f ∧
    Quasi (B.primitiveIso hb ad).symm.arrow.f :=
  ⟨(B.primitiveIso hb ad).quasi,(B.primitiveIso hb ad).symm.quasi⟩

theorem primitive_twist_iso_quasi : Quasi (B.primitiveTwistIso hb M t).arrow.f ∧
    Quasi (B.primitiveTwistIso hb M t).symm.arrow.f :=
  ⟨(B.primitiveTwistIso hb M t).quasi,(B.primitiveTwistIso hb M t).symm.quasi⟩

theorem primitive_span : Quasi (B.fromReduced hb M.ad).f ∧ Quasi (B.fromReducedTwist hb M t).f := by
  have a := B.corner_quasi M t (fun _ => true)
  exact ⟨Arrows.compose _ _ a.1 (B.primitiveIso hb M.ad).symm.quasi,
    Arrows.compose _ _ a.2 (B.primitiveTwistIso hb M t).symm.quasi⟩

#print axioms primitiveIso
#print axioms primitiveTwistIso
#print axioms primitive_span
end Blocks


end Hyper
end Axis
end HigherReconstruction.Characteristic.K
