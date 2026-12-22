import HigherReconstruction.HHBarSmithStrictBase
import HigherReconstruction.HHBarSmithStrictMatrix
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

/-! Both the geometric map and its scalar-congruent conjugate are
strictly unital before and after unfolding the period. -/
namespace Graph.SourceData
open Tail
variable {I' : Type v} [Fintype I'] [DecidableEq I']
    {b : I → MvPowerSeries I k} {b' : I' → MvPowerSeries I' k}
    (X : SourceData k I) (Y : SourceData k I') {d : Bool}

theorem strict_model (sx : X.Square) (hx : Splits X.h b) (dx : Deep b)
    (x : X.TailIdentity) (d : Bool) :
    ∃ L : KoszulModel.Minimal b d (X.weights d) (X.unfolded d), WithUnit (X.T.u,0) L := by
  obtain ⟨c,L,_,_,z⟩ := X.adic_model sx hx dx x d
  have s := (X.valid sx).2.1.unit
  refine ⟨L,X.N.unital.extend d,?_,?_⟩
  · apply projection_unit
    rw [z,Unfold.cross_one,sign_zero,one_smul]
    change c.val * phi X.T X.right [X.T.u] * (c⁻¹).val = 1
    rw [phi_unit X.T X.right s,mul_one]
    exact c.val_inv
  · intro w t h
    have n : X.T.u ∈ w.map Prod.fst := List.mem_map_of_mem (f:=Prod.fst) t
    apply projection_zero L w (List.ne_nil_of_mem t)
    rw [z,phi_higher X.T X.right s _ n (by simpa using h),mul_zero,zero_mul,smul_zero]

abbrev UnitalComparison (d : Bool) := StrictRoute (X.T.u,0) (Y.T.u,0)
  (X.weights d) (Y.weights d) (X.unfolded d) (Y.unfolded d)

theorem strict_adic (sx : X.Square) (sy : Y.Square)
    (hx : Splits X.h b) (hy : Splits Y.h b') (dx : Deep b) (dy : Deep b')
    (x : X.TailIdentity) (y : Y.TailIdentity)
    (z : PointRecovery.Morita.Zigzag (HExt.model b d) (HExt.model b' d))
    (ku : UnitalUniqueness k I I' d) :
    Nonempty (X.UnitalComparison Y d) := by
  obtain ⟨L,a⟩ := X.strict_model sx hx dx x d
  obtain ⟨R,b⟩ := Y.strict_model sy hy dy y d
  exact ku L R a b z

end Graph.SourceData
#print axioms Graph.SourceData.strict_model
#print axioms Graph.SourceData.strict_adic
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K
