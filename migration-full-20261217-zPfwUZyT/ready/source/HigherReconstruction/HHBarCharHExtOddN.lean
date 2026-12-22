import HigherReconstruction.HHBarCharHExtOddDirect
import HigherReconstruction.HHBarCharHExtDegree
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

def N1 (k I : Type*) [Field k] [Fintype I] [DecidableEq I] :
    Submodule k (Clifford k I) where
  carrier := {z | z ∈ grade k I 1 ∧ aug z.snd=0}
  zero_mem' := ⟨Submodule.zero_mem _,map_zero _⟩
  add_mem' := by
    rintro u v ⟨hu,a⟩ ⟨hv,c⟩
    exact ⟨Submodule.add_mem _ hu hv,by rw [snd_add,map_add,a,c,zero_add]⟩
  smul_mem' := by
    rintro r u ⟨hu,a⟩
    refine ⟨Submodule.smul_mem _ r hu,?_⟩
    rw [snd_smul,← IsScalarTower.algebraMap_smul (Periodic k) r u.snd,map_smul,a,smul_zero]

theorem N1_iff {x : Clifford k I} : x ∈ N1 k I ↔ x ∈ grade k I 1 ∧ IsNilpotent x := by
  rw [nil_iff,projection_zero]
  exact ⟨fun h => ⟨h.1,odd_aug h.1.1 (by decide),h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩

theorem left_nil {x : Exterior k I} (hx : IsNilpotent x) : IsNilpotent (base x) :=
  (nil_iff _).mpr ((projection_zero _).mpr ⟨(wedge_nil_iff _).mp hx,map_zero _⟩)

theorem right_nil {x : Exterior k I} (hx : IsNilpotent x) : IsNilpotent (liftR x) :=
  (nil_iff _).mpr ((projection_zero _).mpr ⟨map_zero _,(wedge_nil_iff _).mp hx⟩)

theorem left_square {x : Exterior k I} (hx : x ∈ Intrinsic.square k (Exterior k I)) :
    liftL x ∈ Intrinsic.square k (Clifford k I) := by
  refine Intrinsic.square_map liftL ?_ hx
  intro y z hy hz
  change base (y*z) ∈ _
  rw [map_mul]
  exact Intrinsic.times (left_nil hy) (left_nil hz)

theorem right_square {x : Exterior k I} (hx : x ∈ Intrinsic.square k (Exterior k I)) :
    liftR x ∈ Intrinsic.square k (Clifford k I) := by
  refine Intrinsic.square_map liftR ?_ hx
  intro y z hy hz
  rw [liftR_eq,map_mul,mul_assoc,← liftR_eq]
  exact Intrinsic.times (left_nil hy) (right_nil hz)

def leading (k I : Type*) [Field k] [Fintype I] [DecidableEq I] :
    Clifford k I →ₗ[k] (I → k) where
  toFun x := first k I x.fst
  map_add' x y := map_add (first k I) x.fst y.fst
  map_smul' a x := map_smul (first k I) a x.fst

theorem leading_kill {x : Clifford k I} (hx : x ∈ Intrinsic.square k (Clifford k I)) :
    leading k I x=0 := by
  refine Intrinsic.kill (leading k I) ?_ hx
  intro y z hy hz
  obtain ⟨a,b⟩ := (projection_zero y).mp ((nil_iff _).mp hy)
  obtain ⟨e,f⟩ := (projection_zero z).mp ((nil_iff _).mp hz)
  change first k I (y*z).fst = 0
  rw [fst_mul,← smul_mul_assoc,map_add,first_vanish _ _ ((wedge_nil_iff _).mpr a)
    ((wedge_nil_iff _).mpr e),zero_add]
  apply first_vanish
  · rw [wedge_nil_iff,map_smul,b,smul_zero]
  · rw [wedge_nil_iff,aug_sign,f]

#print axioms N1_iff
#print axioms leading_kill
#print axioms right_square
end Clifford
end HExt
end HigherReconstruction.Characteristic.K
