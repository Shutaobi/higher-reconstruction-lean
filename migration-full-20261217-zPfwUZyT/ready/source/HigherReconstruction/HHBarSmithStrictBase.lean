import HigherReconstruction.HHBarSmithSourceGraph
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

/-! Unmarked, *strictly unital* Kadeishvili uniqueness, as an explicit
external theorem schema. The target unit is the actual dg-algebra
element, not necessarily a chosen basis element. -/
namespace Graph
open KoszulModel (Minimal)
variable {b : I → P k I} {A : Type*} {m : List A → Letters k A} {g : A → ℤ} {d : Bool}

structure WithUnit (x : A) (M : Minimal b d g m) : Prop where
  source : Unfold.Unital g x m
  sends : KoszulModel.value b d 0 (Unfold.forget (M.arrow.f [x])) = (model b d).u
  normalized : Normalized x M.arrow.f

structure StrictRoute {B : Type*}
    (x : A) (y : B) (g : A → ℤ) (t : B → ℤ)
    (m : List A → Letters k A) (r : List B → Letters k B) where
  arrow : Route g t m r
  strict : HigherReconstruction.HHBarMap.Strict x y arrow.terms

def UnitalUniqueness (k : Type u) [Field k] (I J : Type v) [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (d : Bool) : Prop :=
  ∀ {A B : Type (max u v)} {g : A → ℤ} {t : B → ℤ}
    {m : List A → Letters k A} {r : List B → Letters k B}
    {a : I → P k I} {b : J → P k J} {x : A} {y : B}
    (M : Minimal a d g m) (N : Minimal b d t r),
    WithUnit x M → WithUnit y N →
    PointRecovery.Morita.Zigzag (model a d) (model b d) →
    Nonempty (StrictRoute x y g t m r)

theorem Network.unital {T : Palette k I} (N : Network T) : Unfold.Unital T.g T.u N.m where
  degree := T.unit_grade
  closed := N.minimal.zero _
  left a := by rw [N.minimal.pair,T.times_first,T.unit_grade,sign_neg_one,neg_one_smul]
  right a := by rw [N.minimal.pair,T.times_last]
  higher w t h := by rw [N.higher h,Graph.unit _ t]

theorem projection_unit (b : I → MvPowerSeries I k) (d : Bool)
    (x : Letters k (KoszulModel.Label k I × ℤ))
    (e : KoszulModel.matrices k I (Unfold.forget x) = 1) :
    KoszulModel.value b d 0 (Unfold.forget x) = (model b d).u := by
  have v : Unfold.forget x = KoszulModel.write 0 1 (unitB b).property := by
    apply (KoszulModel.matrices k I).injective
    rw [e,KoszulModel.matrices_write,map_one]
  rw [v,KoszulModel.dg_one]

theorem projection_zero (M : Minimal b d g m) (w : List A) (n : w ≠ [])
    (e : KoszulModel.matrices k I (Unfold.forget (M.arrow.f w)) = 0) :
    M.arrow.f w = 0 := by
  apply Unfold.forget_inj d KoszulModel.g (degree g w) (M.arrow.grade w n) (by simp)
  apply (KoszulModel.matrices k I).injective
  rw [e,map_zero,map_zero]

end Graph
#print axioms Graph.Network.unital
#print axioms Graph.projection_unit
#print axioms Graph.projection_zero
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K
