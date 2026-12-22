import HigherReconstruction.HHBarFoldMirror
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
/-! Actual inner automorphisms; no assumption that a chosen operator
intertwining the two factorisations is even. Its conjugation is even. -/
namespace AxisSwap
open HigherReconstruction.Characteristic.Point (negmul mulneg)

structure Change (R I : Type*) [CommRing R] where
  f : DiagonalOrdinary.E R I
  u : DiagonalOrdinary.E R I
  fu : f*u = 1
  uf : u*f = 1
  sign : ∀ x, parity (f*x*u) = f*parity x*u

namespace Change
variable (S T : Change R I)

def equiv : DiagonalOrdinary.E R I ≃ₐ[R] DiagonalOrdinary.E R I where
  toFun x := S.f*x*S.u
  invFun x := S.u*x*S.f
  left_inv x := by
    simp only [mul_assoc]
    rw [S.uf,mul_one,← mul_assoc,S.uf,one_mul]
  right_inv x := by
    simp only [mul_assoc]
    rw [S.fu,mul_one,← mul_assoc,S.fu,one_mul]
  map_mul' x y := by
    simp only [mul_assoc]
    rw [← mul_assoc S.u S.f,S.uf,one_mul]
  map_add' x y := by rw [mul_add,add_mul]
  commutes' c := by rw [← Algebra.commutes,mul_assoc,S.fu,mul_one]

theorem parity_eq (x : DiagonalOrdinary.E R I) :
    parity (S.equiv x) = S.equiv (parity x) := S.sign x

def thenDo : Change R I where
  f := T.f*S.f
  u := S.u*T.u
  fu := by rw [mul_assoc,← mul_assoc S.f,S.fu,one_mul,T.fu]
  uf := by rw [mul_assoc,← mul_assoc T.u,T.uf,one_mul,S.uf]
  sign x := by
    have eq (y : DiagonalOrdinary.E R I) :
        T.f*S.f*y*(S.u*T.u) = T.f*(S.f*y*S.u)*T.u := by simp only [mul_assoc]
    rw [eq,eq,T.sign,S.sign]

theorem then_eq (x : DiagonalOrdinary.E R I) :
    (S.thenDo T).equiv x = T.equiv (S.equiv x) := by
  change T.f*S.f*x*(S.u*T.u) = T.f*(S.f*x*S.u)*T.u
  simp only [mul_assoc]

def reflect (R : Type*) [CommRing R] (i : I) : Change R I where
  f := mirror R i
  u := mirror R i
  fu := mirror_sq _
  uf := mirror_sq _
  sign x := by
    rw [map_mul,map_mul,mirror_odd,negmul,negmul,mulneg,neg_neg]

def overall (R I : Type*) [CommRing R] : Change R I where
  f := grading
  u := grading
  fu := grading_sq
  uf := grading_sq
  sign _ := rfl

def initial (R I : Type*) [CommRing R] : Change R I where
  f := 1
  u := 1
  fu := one_mul _
  uf := one_mul _
  sign x := by rw [one_mul,mul_one,one_mul,mul_one]

theorem initial_eq (x : DiagonalOrdinary.E R I) : (initial R I).equiv x = x := by
  change 1 * x * 1 = _
  rw [one_mul,mul_one]

theorem overall_eq (x : DiagonalOrdinary.E R I) : (overall R I).equiv x = parity x := rfl

theorem reflect_Wg (i j : I) :
    (reflect R i).equiv (Wg R j) = if i=j then Ct R j else Wg R j := mirror_wedge i j

theorem reflect_Ct (i j : I) :
    (reflect R i).equiv (Ct R j) = if i=j then Wg R j else Ct R j := mirror_contract i j

#print axioms then_eq
#print axioms reflect_Wg
#print axioms reflect_Ct
end Change
end AxisSwap
end KoszulModel
end HExt
end HigherReconstruction.Characteristic.K
