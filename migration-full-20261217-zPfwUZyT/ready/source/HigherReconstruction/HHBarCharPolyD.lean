import HigherReconstruction.HHBarCharPolyMatrix
import HigherReconstruction.HHBarCharPolyRing
import HigherReconstruction.HHBarCharSlice

/-! The four morphism differentials are linear over k[t] and preserve
the reduced polynomial section spaces. -/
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

open Polys

def time (i : Bool) (t : k) : k := if i then t else 0

omit [DecidableEq I] [Fintype I] in
theorem time_param (i : Bool) (t : k) : parameter I (time i t) = Cubic.atObj (parameter I t) i := by
  cases i
  · change parameter I (0:k) = 0
    rw [parameter,map_zero,AddMonoidAlgebra.single_zero]
  · rfl

variable {S : Finset I} {z : k → ordinary k I}


omit [DecidableEq I] [Fintype I] in
theorem active (i : Bool) (h : Poly z) : Poly (fun t => parameter I (time i t) • z t) := by
  cases i
  · have e : (fun t => parameter I (time false t) • z t) = 0 := by
      funext t
      rw [time_param]
      change (0 : Target k I) • z t = 0
      rw [zero_smul]
    rw [e]; exact Poly.zero
  · exact h.X

namespace Omission
variable (M : Omission T b) (i j : Bool)

def polyD : (k → ordinary k I) →ₗ[Polynomial k] (k → ordinary k I) where
  toFun z t := M.df (time i t) (time j t) (z t)
  map_add' x y := funext fun t => map_add (M.df (time i t) (time j t)) (x t) (y t)
  map_smul' p x := funext fun t =>
    map_smul (overK (M.df (time i t) (time j t))) (p.eval t) (x t)

theorem polyD_apply (t : k) :
    M.polyD i j z t = M.df (time i t) (time j t) (z t) := rfl

theorem formula (x : ordinary k I) (s t : k) :
    M.df s t x = delta (D b) x + parameter I t • (M.W.op * x) -
      parameter I s • (parity x * M.W.op) := by
  rw [df,mixed_apply,Cubic.T,Cubic.T,delta_apply,add_mul,mul_add,smul_mul_assoc,
    mul_smul_comm]
  abel

theorem preserves (hz : Poly z) : Poly (M.polyD i j z) := by
  have h := (hz.left (overK (delta (D b)))).add
    (active j (hz.left (overK (LinearMap.mulLeft (Target k I) M.W.op))))
  have g := active i (hz.left (overK
    ((LinearMap.mulRight (Target k I) M.W.op).comp parity.toLinearMap)))
  refine (congrArg Poly ?_).mp (h.sub g)
  funext t
  exact (M.formula (z t) _ _).symm

theorem adjust_poly (a : I) (hz : Poly z) :
    Poly (fun t => M.adjust (time j t) a * z t) := by
  have h := active j (hz.left (overK (LinearMap.mulLeft (Target k I)
    (Point.partialOp (e (P k I) a) M.W.op))))
  have e : (fun t => M.adjust (time j t) a * z t) =
      (fun t => parameter I (time j t) • (Point.partialOp (e (P k I) a) M.W.op * z t)) := by
    funext t
    rw [adjust,smul_mul_assoc]
  rw [e]; exact h

variable [CharZero k]
theorem polyD_sq (x : k → ordinary k I) : M.polyD i j (M.polyD i j x) = 0 :=
  funext fun t => M.W.mixed_sq (parameter I (time i t)) (parameter I (time j t)) (x t)

theorem polyD_good (h : S ⊆ T) (hz : z ∈ polyGood k S n) :
    M.polyD i j z ∈ polyGood k S (n+1) :=
  ⟨M.preserves i j hz.1,fun t => M.df_good _ _ h (hz.2 t)⟩

#print axioms polyD_good
#print axioms polyD_sq
end Omission
end Axis
end HigherReconstruction.Characteristic.K
