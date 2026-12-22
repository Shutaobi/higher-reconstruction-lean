import HigherReconstruction.HHBarCharHExtCommon
import HigherReconstruction.DiagonalPointLinear
import HigherReconstruction.DiagonalNonlinearPotential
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

def Deep (b : I → P k I) : Prop := ∀ i, b i ∈ IsLocalRing.maximalIdeal (P k I) ^ 2

theorem split_power (d : ℕ) (h : F ∈ IsLocalRing.maximalIdeal (P k I) ^ (d+1)) :
    ∃ b : I → P k I, Splits F b ∧ ∀ i, b i ∈ IsLocalRing.maximalIdeal (P k I) ^ d := by
  rw [pow_succ'] at h
  refine Submodule.mul_induction_on (C:=fun G => ∃ b : I → P k I,
    Splits G b ∧ ∀ i, b i ∈ IsLocalRing.maximalIdeal (P k I) ^ d) h ?_ ?_
  · intro x hx y hy
    obtain ⟨a,e⟩ := exists_splitting x (maximal_zero hx)
    refine ⟨fun i => a i*y,?_,fun i => Ideal.mul_mem_left _ _ hy⟩
    unfold Splits
    rw [← e,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
  · rintro x y ⟨a,e,ha⟩ ⟨b,d,hb⟩
    refine ⟨fun i => a i + b i,?_,fun i => Ideal.add_mem _ (ha i) (hb i)⟩
    simp only [Splits,mul_add,Finset.sum_add_distrib,show _ = x from e,show _ = y from d]

theorem cubic (h : F ∈ IsLocalRing.maximalIdeal (P k I) ^ 3) : ∃ b, Splits F b ∧ Deep b :=
  split_power 2 h

namespace Deep
variable (d : Deep b)
include d

theorem clean (i : I) : constantCoeff (b i) = 0 :=
  maximal_zero (Ideal.pow_le_self (by decide : 2≠0) (d i))

theorem split (i : I) : ∃ a : I → P k I, Splits (b i) a ∧ ∀ j, constantCoeff (a j) = 0 := by
  obtain ⟨a,e,t⟩ := split_power 1 (d i)
  simp only [pow_one] at t
  exact ⟨a,e,fun j => maximal_zero (t j)⟩

open PointRecovery.Corner
open Axis.MatrixBar
theorem reduced (j : I) : small k I (Vector.field j (D b)) = read (Periodic k) j := by
  rw [reduced_D j d.clean]
  simp only [fun i => vanishes_linear (d i) j,AddMonoidAlgebra.single_zero,zero_smul,
    Finset.sum_const_zero,add_zero]

theorem commutes {x : ordinary k I} (dx : delta (D b) x = 0) :
    Commutes (small k I x) := by
  intro i
  have a := congrArg (small k I) (Vector.inner i x b)
  rw [dx,map_zero,map_sub,map_zero,small_boundary d.clean,sub_zero,map_sub,map_mul,map_mul,
      d.reduced i,show small k I (parity x) = parity (small k I x) from change_parity _ _] at a
  exact a.symm

#print axioms commutes
#print axioms cubic
end Deep

end HExt
end HigherReconstruction.Characteristic.K
