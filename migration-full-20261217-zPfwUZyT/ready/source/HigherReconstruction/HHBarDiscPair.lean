import HigherReconstruction.HHBarSmithNode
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

/-! The arity-two term cancels in *all* output coordinates, not just after
projection onto the degree-zero exterior component. -/

namespace Palette
variable (T : Palette k I) {m : List T.S → Letters k T.S}

def flat : Letters k T.S →ₗ[k] Exterior k I :=
  Finsupp.linearCombination k fun a => a.val

theorem flat_single (a : T.S) (v : k) : T.flat (Finsupp.single a v) = v • a.val :=
  Finsupp.linearCombination_single k v a

theorem flat_axis (i : I) : T.flat (T.axis i) = theta k i := by
  conv_rhs => rw [← T.axis_read i]
  conv_lhs => rw [← Finsupp.sum_single (T.axis i),map_finsuppSum]
  conv_rhs => rw [← Finsupp.sum_single (T.axis i),map_finsuppSum,map_finsuppSum]
  apply Finsupp.sum_congr
  intro a ha
  rw [flat_single,move_single,T.axis_sign i a ha,sub_zero,Int.zero_ediv,
    T.basic.repr_symm_single,T.basic_axis]

def mult : Letters k T.S →ₗ[k] Letters k T.S →ₗ[k] Letters k T.S :=
  ((LinearMap.mul k (Exterior k I)).compl₁₂ T.flat T.flat).compr₂
    (Unfold.forget.comp T.basic.repr.toLinearMap)

theorem eval_pair (hm : T.Minimal m) (i j : I) :
    taylor m (Smith.inputs T.axis [i,j]) =
      Unfold.forget (T.basic.repr (theta k i * theta k j)) := by
  have e : ∀ a b : T.S, taylor m (BarTriangular.word [a,b]) =
      koszulSign k (T.g a) • T.mult (Finsupp.single a 1) (Finsupp.single b 1) := by
    intro a b
    rw [taylor_word]
    change m [a,b] = koszulSign k (T.g a) • Unfold.forget (T.basic.repr
      (T.flat (Finsupp.single a 1)*T.flat (Finsupp.single b 1)))
    rw [T.flat_single,T.flat_single,one_smul,one_smul]
    exact hm.pair a b
  simp only [Smith.inputs,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    Function.comp_apply,mul_one]
  rw [signed_binary _ T.g T.mult e,parityLetter_grade T.g 0 _ (T.axis_sign i),sign_zero,one_smul]
  change Unfold.forget (T.basic.repr (T.flat (T.axis i)*T.flat (T.axis j))) = _
  rw [T.flat_axis,T.flat_axis]

theorem eval_anti (hm : T.Minimal m) (i j : I) :
    taylor m (Smith.inputs T.axis [i,j]) + taylor m (Smith.inputs T.axis [j,i]) = 0 := by
  rw [T.eval_pair hm,T.eval_pair hm,← map_add,← map_add]
  have e : theta k i * theta k j + theta k j * theta k i = 0 :=
    ExteriorAlgebra.ι_add_mul_swap _ _
  rw [e,map_zero,map_zero]

end Palette
#print axioms Palette.flat_axis
#print axioms Palette.eval_anti
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K
