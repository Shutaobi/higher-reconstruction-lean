import HigherReconstruction.HHBarCharHExtUnaryPair
import HigherReconstruction.HHBarCharHExtUnaryUnderlying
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
  HigherReconstruction.HHBarMap
namespace Taylor
variable {A B C : Type*} {g : A → ℤ} {h : B → ℤ} {m : List A → Letters k A}
    {r : List B → Letters k B} {f : List A → Letters k B}
variable {P : Layers k X} {Q : Layers k Y} {D : Weights P} {E : Weights Q}
    (T : Frame D) (S : Frame E) (c : List T.B → Letters k S.B)
variable [IsScalarTower k X X] [SMulCommClass k X X]
    [IsScalarTower k Y Y] [SMulCommClass k Y Y]

def product : Letters k T.B →ₗ[k] Letters k T.B →ₗ[k] Letters k T.B :=
  ((LinearMap.mul k X).compl₁₂ T.decode.toLinearMap T.decode.toLinearMap).compr₂
    T.basis.repr.toLinearMap

theorem product_single (i j : T.B) :
    product T (Finsupp.single i 1) (Finsupp.single j 1) =
      T.basis.repr (T.basis i * T.basis j) := by
  change T.basis.repr (T.decode _ * T.decode _) = _
  rw [T.decode_single,T.decode_single]

/-- The geometric content of the binary coefficients on each side.
The higher m have no restrictions here because only two letters are used. -/
structure Minimal (m : List T.B → Letters k T.B) : Prop where
  zero : ∀ i, m [i] = 0
  pair : ∀ i j, m [i,j] = koszulSign k (T.g i) • T.basis.repr (T.basis i * T.basis j)

variable {s : List T.B → Letters k T.B} {t : List S.B → Letters k S.B}
    (hs : Minimal T s) (ht : Minimal S t) (u : Function.Bijective (unary c))
    (gc : Graded T.g S.g c)
    (chain : (expand c).comp (insertionBar T.g s) = (insertionBar S.g t).comp (expand c))

include hs ht gc chain in
theorem multiply_basis (i j : T.B) :
    underlying T S c u (T.basis i * T.basis j) =
      underlying T S c u (T.basis i) * underlying T S c u (T.basis j) := by
  have e := unsuspend hs.zero ht.zero gc chain (product T) (product S)
    (fun p q => by rw [product_single,hs.pair]) (fun p q => by rw [product_single,ht.pair]) i j
  rw [product_single] at e
  rw [underlying_basis,underlying_basis]
  change S.decode (unary c (T.basis.repr _)) = _
  rw [e]
  exact S.basis.repr.symm_apply_apply _

include hs ht gc chain in
theorem multiply (x y : X) :
    underlying T S c u (x*y) = underlying T S c u x * underlying T S c u y := by
  let G := (underlying T S c u).toLinearMap
  have h : (LinearMap.mul k X).compr₂ G = (LinearMap.mul k Y).compl₁₂ G G := by
    apply T.basis.ext
    intro i
    apply T.basis.ext
    intro j
    exact multiply_basis T S c hs ht u gc chain i j
  exact LinearMap.congr_fun (LinearMap.congr_fun h x) y

def total : Total k X Y := ⟨underlying T S c u,multiply T S c hs ht u gc chain⟩

#print axioms multiply_basis
#print axioms total
end Taylor
end Unary
end HExt
end HigherReconstruction.Characteristic.K
