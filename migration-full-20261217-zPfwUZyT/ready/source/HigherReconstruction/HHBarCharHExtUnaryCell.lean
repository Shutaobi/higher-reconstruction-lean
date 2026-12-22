import HigherReconstruction.HHBarCharHExtUnaryWeights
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
/-- The two generating bigraded pieces. Only the object is presented:
the comparison is not assumed to respect a period or its square root. -/
structure Cell {P : Layers k X} (D : Weights P) (I : Type*) (d : ℤ) where
  theta : (I → k) →ₗ[k] X
  first : X →ₗ[k] (I → k)
  first_theta : ∀ v, first (theta v) = v
  order : ∀ v, theta v ∈ P.slice 1
  grade : ∀ v, theta v ∈ D.w 1
  pure : ∀ {x}, x ∈ P.slice 1 → x ∈ D.w 1 → theta (first x)=x
  root : X
  nz : root ≠ 0
  count : root ∈ P.slice 0
  weight : root ∈ D.w d
  coeff : X → k
  line : ∀ {x}, x ∈ P.slice 0 → x ∈ D.w d → x = coeff x • root

namespace Cell
variable [Fintype J] [DecidableEq J]
variable {P : Layers k X} {Q : Layers k Y} {D : Weights P} {E : Weights Q}
    {d : ℤ} (R : Cell D I d) (S : Cell E J d) (L : Strict D E)

def block : (I → k) →ₗ[k] (J → k) := S.first.comp (L.e.toLinearMap.comp R.theta)

theorem on_theta (v : I → k) : L.e (R.theta v) = S.theta (R.block S L v) :=
  (S.pure (L.order.mp (R.order v)) (L.grade.mp (R.grade v))).symm

theorem block_inverse (v : I → k) : S.block R L.symm (R.block S L v)=v := by
  change R.first (L.e.symm (S.theta (R.block S L v)))=v
  rw [←R.on_theta S L v,LinearEquiv.symm_apply_apply,R.first_theta]

def change : (I → k) ≃ₗ[k] (J → k) :=
  { R.block S L with
    invFun := S.block R L.symm
    left_inv := R.block_inverse S L
    right_inv := S.block_inverse R L.symm }

theorem forward (v : I → k) : L.e (R.theta v) = S.theta (R.change S L v) :=
  R.on_theta S L v

theorem backward (v : J → k) : L.e.symm (S.theta v) = R.theta ((R.change S L).symm v) :=
  S.on_theta R L.symm v

theorem on_root : L.e R.root = S.coeff (L.e R.root) • S.root :=
  S.line (L.order.mp R.count) (L.grade.mp R.weight)

theorem nonzero : S.coeff (L.e R.root) ≠ 0 := by
  intro h
  have t := R.on_root S L
  rw [h,zero_smul] at t
  exact R.nz (L.e.injective (t.trans (map_zero _).symm))

def scalar : kˣ := Units.mk0 _ (R.nonzero S L)

theorem send : L.e R.root = (R.scalar S L : k) • S.root := R.on_root S L

theorem undo : L.e.symm S.root = ((R.scalar S L)⁻¹ : kˣ).val • R.root := by
  apply L.e.injective
  rw [LinearEquiv.apply_symm_apply,map_smul,R.send S L,smul_smul]
  change S.root = ((R.scalar S L).inv * (R.scalar S L).val) • S.root
  rw [(R.scalar S L).inv_val,one_smul]

#print axioms change
#print axioms send
#print axioms undo
end Cell
end Unary
end HExt
end HigherReconstruction.Characteristic.K
