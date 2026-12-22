import HigherReconstruction.HHBarKoszulClass
import HigherReconstruction.HHBarElevSigns
import HigherReconstruction.HHBarElevCompose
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
/-! Named mathematical input: Smith's selected minimal model supplied
with its actual map to the parity Koszul endomorphisms. Both the
right-counted Taylor equations and its quasi-isomorphism transport
to the left convention; they are not asked for again in integer degrees. -/
variable {A : Type*} {h : A → ℤ} {m : List A → Letters k A}
structure SmithMap (b : I → P k I) (h : A → ℤ) (m : List A → Letters k A) where
  f : List A → Letters k (Label k I)
  empty : f [] = 0
  grade : Parity h g 0 f
  eq4 : Unfold.Smith.Eq4 h g m (Unfold.Smith.adjust g (raw b)) f
  qi : Unfold.LeftQuasi f (Unfold.Smith.adjust g (raw b))

open Unfold.Smith
def SmithMap.point (P : SmithMap b h m) : Point b h (adjust h m) where
  f := P.f
  empty := P.empty
  grade := P.grade
  chain := (Unfold.Smith.eq4 P.grade).mp (by rw [invol]; exact P.eq4)
  qi := by
    have v := change_qi (adjusted (raw_grade b)) P.qi
    rw [invol] at v
    exact v

def SmithMap.rolled (P : SmithMap b h m) (hm : Parity h h 1 m) (d : Bool) :
    Arrow b d (Unfold.wt d h) (Unfold.lift d h h 1 (adjust h m)) :=
  P.point.unfold (adjusted hm) d

def Arrow.compose {B : Type*} {l : B → ℤ} {r : List B → Letters k B}
    (U : Arrow b d l r) (E : Unfold.Route h l m r) : Arrow b d h m where
  f := E.before U.f
  empty := E.before_nil _
  grade := E.before_grade _ U.grade
  chain := E.before_chain _ U.chain
  qi n := E.before_qi _ (U.qi n)

theorem Arrow.compose_chain {B : Type*} {l : B → ℤ} {r : List B → Letters k B}
    (U : Arrow b d l r) (E : Unfold.Route h l m r) :
    expand (U.compose E).f = (expand U.f).comp E.e.toLinearMap := E.before_expansion U.f

theorem Arrow.compose_unary {B : Type*} {l : B → ℤ} {r : List B → Letters k B}
    (U : Arrow b d l r) (E : Unfold.Route h l m r) (x : Letters k A) :
    unary (U.compose E).f x = unary U.f (unary E.terms x) := E.before_unary U.f x

#print axioms SmithMap.point
#print axioms SmithMap.rolled
#print axioms Arrow.compose
#print axioms Arrow.compose_unary
end KoszulModel
end HExt
end HigherReconstruction.Characteristic.K
