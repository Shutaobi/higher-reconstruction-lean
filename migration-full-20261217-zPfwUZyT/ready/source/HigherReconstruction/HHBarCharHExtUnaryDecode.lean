import HigherReconstruction.HHBarCharHExtUnaryBasis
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
namespace Frame
variable {P : Layers k X} {D : Weights P} (T : Frame D)

def pick (n : ℤ) : Module.End k X :=
  (DirectSum.toModule k ℤ X (fun m => if m=n then (D.w m).subtype else 0)).comp
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap D.w) D.direct).symm.toLinearMap

theorem pick_weight (n : ℤ) (h : x ∈ D.w p) :
    pick (D:=D) n x = if p=n then x else 0 := by
  let s := LinearEquiv.ofBijective (DirectSum.coeLinearMap D.w) D.direct
  let z : D.w p := ⟨x,h⟩
  let w := DirectSum.lof k ℤ (fun i => D.w i) p z
  have e : s w = x := DirectSum.coeLinearMap_of D.w p z
  change DirectSum.toModule k ℤ X _ (s.symm x) = _
  conv_lhs => rw [← e,LinearEquiv.symm_apply_apply]
  unfold w
  rw [DirectSum.toModule_lof]
  split <;> rfl

theorem coord_weight (i : T.B) :
    (T.basis.coord i).comp (pick (D:=D) (T.g i+1)) = T.basis.coord i := by
  apply T.basis.ext
  intro j
  rw [LinearMap.comp_apply,pick_weight _ (T.degree j)]
  split
  · rfl
  · next ne =>
    rw [map_zero]
    change 0 = T.basis.repr (T.basis j) i
    have e : i ≠ j := fun h => ne (congrArg (fun j => T.g j+1) h.symm)
    rw [Module.Basis.repr_self,Finsupp.single_eq_of_ne e]

theorem support (h : x ∈ D.w n) (i : T.B) (hi : i ∈ (T.basis.repr x).support) :
    T.g i+1 = n := by
  by_contra ne
  apply Finsupp.mem_support_iff.mp hi
  change T.basis.coord i x = 0
  rw [← T.coord_weight i,LinearMap.comp_apply,pick_weight _ h,if_neg (Ne.symm ne),map_zero]

abbrev decode : Letters k T.B ≃ₗ[k] X := T.basis.repr.symm

theorem decode_single (i : T.B) : T.decode (Finsupp.single i 1) = T.basis i := by
  rw [decode,←T.basis.repr_self i,LinearEquiv.symm_apply_apply]

theorem decoded (y : Letters k T.B) (h : ∀ i ∈ y.support, T.g i+1=n) :
    T.decode y ∈ D.w n := by
  have z : y = ∑ i ∈ y.support,y i • Finsupp.single i (1:k) := by
    conv_lhs => rw [← Finsupp.sum_single y]
    unfold Finsupp.sum
    exact Finset.sum_congr rfl fun i _ => by rw [Finsupp.smul_single',mul_one]
  rw [z,map_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [map_smul,T.decode_single,←h i hi]
  exact Submodule.smul_mem _ _ (T.degree i)

theorem unit_grade (one : (1:X) ∈ D.w 0) : T.g T.u = -1 := by
  have hu : T.basis T.u ∈ D.w 0 := by rw [T.one];exact one
  have e : T.g T.u+1=0 := T.support hu T.u (by
    rw [T.basis.repr_self,Finsupp.mem_support_iff,Finsupp.single_eq_same];exact one_ne_zero)
  omega

#print axioms support
#print axioms decoded
end Frame
end Unary
end HExt
end HigherReconstruction.Characteristic.K
