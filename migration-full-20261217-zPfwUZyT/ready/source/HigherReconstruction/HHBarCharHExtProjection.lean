import HigherReconstruction.HHBarCharHExtLaurent
import HigherReconstruction.HHBarCharHExtAxes
import Mathlib.Tactic.Ring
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

namespace Clifford

def projection (k I : Type*) [Field k] [Fintype I] [DecidableEq I] : Clifford k I →+* Periodic k where
  toFun x := Laurent.join (aug x.fst) (aug x.snd)
  map_one' := by simp [Laurent.join]
  map_zero' := by simp [Laurent.join]
  map_add' x y := by
    simp only [Laurent.join,fst_add,snd_add,map_add,mul_add]
    abel
  map_mul' x y := by
    simp only [Laurent.join,fst_mul,snd_mul,map_add,map_mul,map_smul,smul_eq_mul,
      aug_sign,Laurent.embed_period]
    ring

theorem projection_zero (z : Clifford k I) :
    projection k I z = 0 ↔ aug z.fst=0 ∧ aug z.snd=0 :=
  Laurent.zero_iff (aug z.fst) (aug z.snd)

theorem projection_onto : Function.Surjective (projection k I) := by
  intro z
  obtain ⟨x,y,e⟩ := Laurent.onto z
  refine ⟨pair (algebraMap (Periodic k) (Exterior k I) x) (algebraMap (Periodic k) (Exterior k I) y),?_⟩
  change Laurent.join (aug (algebraMap (Periodic k) (Exterior k I) x))
    (aug (algebraMap (Periodic k) (Exterior k I) y)) = z
  rw [AlgHom.commutes,AlgHom.commutes,Algebra.algebraMap_self_apply,Algebra.algebraMap_self_apply,e]

theorem projection_Q : projection k I (Q k I) = period k 1 := by
  change Laurent.join (aug (0:Exterior k I)) (aug (1:Exterior k I)) = _
  simp [Laurent.join]

theorem projection_theta (i : I) :
    projection k I (base (theta k i)) = 0 := by
  rw [projection_zero,fst_base,snd_base,theta,aug_ι,map_zero]
  exact ⟨rfl,rfl⟩

#print axioms projection
#print axioms projection_onto
#print axioms projection_zero
end Clifford
end HExt
end HigherReconstruction.Characteristic.K
