import HigherReconstruction.HHBarMonoPalette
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

/-! Two independent projections (exterior count, then total degree) recover
the Laurent power. Reversing this shift gives an explicit dual linear
functional. No freeness over k[u,u⁻¹] is assumed. -/

abbrev take (k I : Type*) [Field k] [Fintype I] [DecidableEq I] [CharZero k] (a : ℤ) :=
  Frame.pick (D:=evenWeights k I) a

theorem take_piece (a : ℤ) {x : Exterior k I} (h : x ∈ piece k I n) :
    take k I a x = if n=a then x else 0 := Frame.pick_weight (D:=evenWeights k I) a h

def scale (k I : Type*) [Field k] (j : ℤ) : Module.End k (Exterior k I) where
  toFun x := period k j • x
  map_add' _ _ := smul_add _ _ _
  map_smul' _ _ := smul_comm _ _ _

theorem shift_piece (j : ℤ) {x : Exterior k I} (h : x ∈ piece k I n) :
    period k j • x ∈ piece k I (2*j+n) := by
  rw [Algebra.smul_def]
  exact piece_mul (piece_laurent (Mono.single 1 j rfl)) h

theorem undo (j : ℤ) (x : Exterior k I) :
    period k (-j) • period k j • x = x := by
  rw [← mul_smul, periods, neg_add_cancel, show period k 0 = 1 from rfl, one_smul]

namespace Palette
variable (P : Palette k I)

def even (x : P.S × ℤ) := period k x.2 • x.1.val

theorem even_order (x : P.S × ℤ) : P.even x ∈ exactX k I (P.size x.1) :=
  over _ (P.order x.1)

theorem even_weight (x : P.S × ℤ) :
    P.even x ∈ piece k I (2*x.2+(P.size x.1:ℤ)) := shift_piece _ (P.weight x.1)

def dual (x : P.S × ℤ) : Exterior k I →ₗ[k] k :=
  (P.coefficient x.1).comp ((scale k I (-x.2)).comp
    ((take k I (2*x.2+(P.size x.1:ℤ))).comp ((evenLayers k I).project (P.size x.1))))

theorem dual_self (x : P.S × ℤ) : P.dual x (P.even x) = 1 := by
  have s : P.even x ∈ (evenLayers k I).slice (P.size x.1) := P.even_order x
  rw [dual, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    Layers.project_slice _ _ s, if_pos rfl, take_piece _ (P.even_weight x), if_pos rfl]
  change P.coefficient x.1 (period k (-x.2) • period k x.2 • x.1.val) = _
  rw [undo, P.coefficient_self]

theorem dual_ne {x y : P.S × ℤ} (h : y≠x) : P.dual x (P.even y) = 0 := by
  have s : P.even y ∈ (evenLayers k I).slice (P.size y.1) := P.even_order y
  rw [dual, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    Layers.project_slice _ _ s]
  split
  · next he =>
      rw [take_piece _ (P.even_weight y)]
      split
      · next hn =>
          have e : y.2=x.2 := by omega
          change P.coefficient x.1 (period k (-x.2) • period k y.2 • y.1.val) = _
          rw [e, undo, P.coefficient_ne (fun r => h (Prod.ext r e))]
      · rw [map_zero,map_zero]
  · rw [map_zero,map_zero,map_zero]

theorem independent : LinearIndependent k P.even := by
  rw [linearIndependent_iff']
  intro T z ez x hx
  have e := congrArg (P.dual x) ez
  rw [map_sum, Finset.sum_eq_single_of_mem x hx, map_smul, P.dual_self,
    smul_eq_mul, mul_one, map_zero] at e
  · exact e
  · intro y _ h
    rw [map_smul,P.dual_ne h,smul_zero]

end Palette
#print axioms Palette.independent
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K
