import HigherReconstruction.HHBarDiscPair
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

/-! The abstract selected palette actually contains each individual
generator. This is needed for the repeated-input calculation: no arbitrary
basis change or assumption about which label was selected is hidden here. -/

namespace Palette
variable (T : Palette k I)

theorem has_generator (i : I) : theta k i ∈ T.S := by
  classical
  by_contra hn
  have e : first k I (T.flat (T.axis i)) i = 0 := by
    rw [← Finsupp.sum_single (T.axis i),map_finsuppSum,map_finsuppSum,Finsupp.sum,Finset.sum_apply]
    refine Finset.sum_eq_zero ?_
    intro a ha
    have t := T.axis_sign i a ha
    have l : (T.repr a).length = 1 := by
      unfold g size at t
      omega
    obtain ⟨j,hj⟩ := List.length_eq_one_iff.mp l
    have ea : a.val = theta k j := by
      rw [← T.word_eq a,hj,wedge,List.map_singleton,List.prod_singleton]
    have he : i ≠ j := by
      rintro rfl
      exact hn (ea ▸ a.property)
    rw [T.flat_single,ea,map_smul,Pi.smul_apply,first_theta,if_neg he,smul_zero]
  rw [T.flat_axis,first_theta,if_pos rfl] at e
  exact one_ne_zero e

def gen (i : I) : T.S := ⟨theta k i,T.has_generator i⟩

theorem gen_axis (i : I) : T.axis i = Finsupp.single (T.gen i) 1 := by
  change Unfold.forget (T.basic.repr (T.gen i).val) = _
  rw [← T.basic_axis,T.basic.repr_self,Unfold.forget_single]

theorem gen_degree (i : I) : T.g (T.gen i) = 0 := by
  apply T.axis_sign i
  rw [T.gen_axis]
  rw [Finsupp.mem_support_iff,Finsupp.single_eq_same];exact one_ne_zero

theorem gen_size (i : I) : T.size (T.gen i) = 1 := by
  have e := T.gen_degree i
  unfold g at e
  omega

theorem gen_inputs (v : List I) :
    Smith.inputs T.axis v = BarTriangular.word (v.map T.gen) := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    change BarTriangular.letter (T.axis a) * Smith.inputs T.axis v = _
    rw [T.gen_axis,letter_single,one_smul,ih,← BarTriangular.word_append]
    rfl

theorem gen_taylor (m : List T.S → Letters k T.S) {v : List I} (hv : v ≠ []) :
    taylor m (Smith.inputs T.axis v) = m (v.map T.gen) := by
  rw [gen_inputs,taylor_word]
  cases v with
  | nil => contradiction
  | cons => rfl

end Palette
#print axioms Palette.has_generator
#print axioms Palette.gen_taylor
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K
