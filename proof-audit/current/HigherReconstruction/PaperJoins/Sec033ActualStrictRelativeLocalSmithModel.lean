import HigherReconstruction.PaperJoins.Sec033ActualRelativeFoldReunfoldAllGradedArrays
import HigherReconstruction.HHBarSmithStrictAdic

/-! The SAME actual strict local Smith minimal source used in the
original paper is genuinely period-balanced: its arrow is exactly
Point.unfold of the actual coefficient map. This supplies the local
relative minimal models without having to invert an unmarked local
route or choose a new primitive. -/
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
open Intrinsic
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
open HigherReconstruction.Characteristic.Unfold
namespace Unary.Monomial.Graph.SourceData
open Tail
universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {b : I→MvPowerSeries I k} (X : SourceData k I)
set_option maxHeartbeats 1300000
set_option maxRecDepth 3500

theorem actualStrictRelativeModel33 (sx : X.Square) (hx : Splits X.h b) (dx : Deep b)
    (x : X.TailIdentity) (d : Bool) :
    ∃ L : KoszulModel.Minimal b d (X.weights d) (X.unfolded d),
      WithUnit (X.T.u,0) L ∧
      RelativePeriodArray33 (factor d) L.arrow.f ∧
      RelativePeriodArray33 (factor d) (X.unfolded d) := by
  obtain ⟨u,a,_,z⟩ := Relations.at_Koszul (X.valid sx).2.1 x hx dx
  let L := X.directMinimal a sx d
  have z' (w : List (X.T.S×ℤ)) :
      KoszulModel.matrices k I (Unfold.forget (L.arrow.f w)) =
      koszulSign k (Unfold.cross d X.T.g w) •
        (u.c.val * phi X.T X.right (w.map Prod.fst) * (u.c⁻¹).val) := by
    change KoszulModel.matrices k I (Unfold.forget ((X.directMinimal a sx d).arrow.f w))=_
    rw [X.direct_projection,z]
  have hu := (X.valid sx).2.1.unit
  refine ⟨L,⟨X.N.unital.extend d,?_,?_⟩,?_,?_⟩
  · apply projection_unit
    rw [z',Unfold.cross_one,sign_zero,one_smul]
    change u.c.val * phi X.T X.right [X.T.u] * (u.c⁻¹).val=1
    rw [phi_unit X.T X.right hu,mul_one]
    exact u.c.val_inv
  · intro w t ht
    have n : X.T.u∈w.map Prod.fst := List.mem_map_of_mem (f:=Prod.fst) t
    apply projection_zero L w (List.ne_nil_of_mem t)
    rw [z',phi_higher X.T X.right hu _ n (by simpa using ht),mul_zero,zero_mul,smul_zero]
  · change RelativePeriodArray33 (factor d) (Unfold.lift d X.T.g KoszulModel.g 0 (X.leftPoint a).f)
    exact originalUnfolded_is_relative33 d X.T.g KoszulModel.g 0 _ (X.leftPoint a).grade
  · exact originalUnfolded_is_relative33 d X.T.g X.T.g 1 X.N.m X.N.grade

#print axioms actualStrictRelativeModel33
end Unary.Monomial.Graph.SourceData
end HExt
end HigherReconstruction.Characteristic.K
