import HigherReconstruction.HHBarKoszulRead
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
/-! Evaluation on true integer-graded letters. The second summand of
Square.Row is in degree n−1, not in degree n. -/

def compressed (b : I → P k I) (d : Bool) (n : ℤ) :
    Bucket k d (g (k:=k) (I:=I)) (n-1) ≃ₗ[k] (model b d).c.X n := by
  let L := (value b d n).comp (Bucket k d (g (k:=k) (I:=I)) (n-1)).subtype
  refine LinearEquiv.ofBijective L ⟨?_,?_⟩
  · intro x y e
    apply sub_eq_zero.mp
    exact Subtype.ext (value_inj b d n (x-y).property
      (show L (x-y) = 0 by rw [map_sub,e,sub_self]))
  · intro y
    obtain ⟨x,hx,e⟩ := value_onto b d n y
    exact ⟨⟨x,hx⟩,e⟩

abbrev target (k I : Type*) [Field k] [Fintype I] (d : Bool) (n : ℤ) :=
  Fiber k (Unfold.wt d (g (k:=k) (I:=I))) (n-1)

def dg (b : I → P k I) (d : Bool) (n : ℤ) :
    target k I d n ≃ₗ[k] (model b d).c.X n :=
  (Unfold.fiberEquiv k d g (n-1)).trans (compressed b d n)

theorem dg_apply (b : I → P k I) (d : Bool) (n : ℤ) (v : target k I d n) :
    dg b d n v = value b d n (Unfold.forget v.val) := rfl

theorem dg_one (b : I → P k I) (d : Bool) :
    value b d 0 (write 0 1 (unitB b).property) = (model b d).u := by
  cases d
  · exact Subtype.ext (read_write (unitB b).property)
  · exact Prod.ext (Subtype.ext (read_write (unitB b).property))
      (Subtype.ext (read_zero (q:=0-1) (unitB b).property (by decide)))

#print axioms compressed
#print axioms dg
#print axioms dg_one
end KoszulModel
end HExt
end HigherReconstruction.Characteristic.K
