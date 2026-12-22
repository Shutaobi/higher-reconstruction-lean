import HigherReconstruction.HHBarCharHExtLift
import HigherReconstruction.DiagonalDGAStar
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

open DiagonalEnriched

theorem small_k (a : k) (f : ordinary k I) :
    small k I (a • f) = algebraMap k (Periodic k) a • small k I f := by
  change small k I (AddMonoidAlgebra.single (0:ℤ) (MvPowerSeries.C a : P k I) • f) = _
  rw [small,change_smul,origin_single,constantCoeff_C]
  rfl

namespace Deep
variable (d : Deep b)
include d

theorem same (x y : cycles (ordinaryK b) n) :
    cls (ordinaryK b) n x = cls (ordinaryK b) n y ↔
    small k I x.val.val = small k I y.val.val := by
  obtain ⟨m,rfl⟩ : ∃ m:ℤ,n=m+1 := ⟨n-1,by omega⟩
  rw [cls_eq,boundary_at]
  exact origin_iff d.clean _ _ x.property y.property

def readH (n : ℤ) : H (ordinaryK b) n →+ DiagonalMixed.End k I where
  toFun := Quotient.lift (fun x => small k I x.val.val)
    (fun x y h => (d.same x y).mp (Quotient.sound h))
  map_zero' := map_zero (small k I)
  map_add' x y := by
    induction x using Quotient.inductionOn with | _ x =>
    induction y using Quotient.inductionOn with | _ y =>
    exact map_add (small k I) x.val.val y.val.val

theorem read_cls (x : cycles (ordinaryK b) n) :
    d.readH n (cls (ordinaryK b) n x) = small k I x.val.val := rfl

theorem read_inj : Function.Injective (d.readH n) := by
  intro x y
  obtain ⟨x,rfl⟩ := (exacts (ordinaryK b) n).mkQ_surjective x
  obtain ⟨y,rfl⟩ := (exacts (ordinaryK b) n).mkQ_surjective y
  exact (d.same x y).mpr

theorem read_smul (a : k) (x : H (ordinaryK b) n) :
    d.readH n (a • x) = algebraMap k (Periodic k) a • d.readH n x := by
  obtain ⟨x,rfl⟩ := (exacts (ordinaryK b) n).mkQ_surjective x
  rw [← map_smul,read_cls,read_cls]
  exact small_k a x.val.val

theorem read_mul (x : H (ordinaryK b) p) (y : H (ordinaryK b) q) :
    d.readH (p+q) ((ordinaryAlgebra b).classMul (p:=p) (q:=q) x y) =
    d.readH p x * d.readH q y := by
  obtain ⟨x,rfl⟩ := (exacts (ordinaryK b) p).mkQ_surjective x
  obtain ⟨y,rfl⟩ := (exacts (ordinaryK b) q).mkQ_surjective y
  refine (congrArg (d.readH (p+q)) ((ordinaryAlgebra b).classMul_cls (p:=p) (q:=q) x y)).trans ?_
  exact map_mul (small k I) x.val.val y.val.val

theorem read_one :
    d.readH 0 (cls (ordinaryK b) 0 ⟨unitB b,ordinary_d_unit b⟩) = 1 :=
  map_one (small k I)

#print axioms read_mul
#print axioms read_inj
end Deep
end HExt
end HigherReconstruction.Characteristic.K
