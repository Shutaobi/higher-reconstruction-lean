import HigherReconstruction.HHBarKoszulProduct
import HigherReconstruction.HHBarElevDG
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
/-! The entire unfolded target bar is a differential. It is induced by
the actual differential and product, not inserted into the realization
data as a premise. Collapsing to the unrolled labels recovers the
two-periodic equation as well. -/
open BarVariation (insertionBar)
variable (b : I → P k I)
def present (d : Bool) :
    Unfold.Presented (model b d) (graded k I d) (operations b d) where
  frame := dg b d
  d := d_symm b d
  mul := mul_symm b d
  zero := by simp [operations,Unfold.lift,raw]
  higher := no_higher b d

theorem target_square (d : Bool) :
    (insertionBar (graded k I d) (operations b d)).comp
      (insertionBar (graded k I d) (operations b d)) = 0 :=
  (present b d).bar_square

theorem raw_square : (insertionBar g (raw b)).comp (insertionBar g (raw b)) = 0 := by
  apply HHBarMap.ext_word
  intro w
  have he := congrArg (Unfold.collapse false g)
    (LinearMap.congr_fun (target_square b false) (BarTriangular.word (Unfold.plain w)))
  unfold graded operations at he
  rw [LinearMap.comp_apply,LinearMap.zero_apply,map_zero,(raw_grade b).collapse_insert,
    (raw_grade b).collapse_insert,Unfold.collapse_word,Unfold.cross_plain,
    BarDesuspension.sign_zero,one_smul,Unfold.plain_fst] at he
  exact he

#print axioms target_square
#print axioms raw_square
end KoszulModel
end HExt
end HigherReconstruction.Characteristic.K
