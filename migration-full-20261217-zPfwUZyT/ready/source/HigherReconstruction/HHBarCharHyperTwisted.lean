import HigherReconstruction.HHBarCharHyperPair
import HigherReconstruction.HHBarCharDGCornerQuasi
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

open MatrixBar
variable [CharZero k] (M : Omission T b) (t : k)

/-- The actual endomorphism algebra with differential [D+tW,−]. -/
def twisted : DiagonalDGA.Algebra.{u,max u v} k where
  c := M.full t t
  u := unitB b
  m := ordinaryMul b
  du := by
    apply Subtype.ext
    change mixed (M.W.T (parameter I t)) (M.W.T (parameter I t)) 1 = 0
    rw [mixed_apply,map_one,mul_one,one_mul,sub_self]
  unit x := ⟨Subtype.ext (one_mul x.val),Subtype.ext (mul_one x.val)⟩
  assoc _ _ x y z := Subtype.ext (mul_assoc x.val y.val z.val)
  leibniz {p q n} e x y := by
    apply Subtype.ext
    change mixed (M.W.T (parameter I t)) (M.W.T (parameter I t)) (x.val*y.val) = _
    rw [M.W.leibniz _ (parameter I t),parity_twist p _ x.property]
    unfold DiagonalWeights.twist
    split
    · rfl
    · rw [Point.negmul]; rfl

def includeTwist : Morphism (RingHom.id k) (algebra M.ad) (twisted M t) where
  f := {
    app _ := {
      toFun x := ⟨x.val,x.property.1⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    comm _ x := Subtype.ext (M.untwisted t x.property) }
  one := rfl
  mul _ _ _ := rfl

theorem twist_quasi : Quasi (includeTwist M t).f where
  lift n y hy := by
    obtain ⟨x,hx,w,hw⟩ := (M.end_quasi t).lift n y hy
    refine ⟨x,Subtype.ext ?_,w,hw⟩
    change delta (D b) x.val=0
    rw [← M.untwisted t x.property]
    exact congrArg Subtype.val hx
  detect n x hx h := by
    obtain ⟨w,hw⟩ := (M.end_quasi t).detect n x (Subtype.ext (by
      change M.df t t x.val=0
      rw [M.untwisted t x.property]
      exact congrArg Subtype.val hx)) h
    refine ⟨w,Subtype.ext ?_⟩
    change delta (D b) w.val = x.val
    rw [← M.untwisted t w.property]
    exact congrArg Subtype.val hw

#print axioms twisted
#print axioms twist_quasi


end Hyper
end Axis
end HigherReconstruction.Characteristic.K
