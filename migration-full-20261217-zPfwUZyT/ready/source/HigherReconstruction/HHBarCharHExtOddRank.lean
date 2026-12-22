import HigherReconstruction.HHBarCharHExtOddN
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

theorem odd_kernel (x : Clifford k I) (hx : x ∈ N1 k I) :
    leading k I x = 0 ↔ x ∈ Intrinsic.square k (Clifford k I) := by
  refine ⟨fun e => ?_,leading_kill⟩
  have a := left_square ((even_kernel x.fst hx.1.1).mp e)
  have h : x.snd ∈ piece k I (1-1) := hx.1.2
  rw [sub_self] at h
  have b := right_square (zero_square h hx.2)
  rw [← add_components x]
  exact Submodule.add_mem _ a b

theorem odd_onto (f : I → k) : ∃ z ∈ N1 k I, leading k I z=f :=
  ⟨base (sectionOne f),⟨⟨section_grade f,Submodule.zero_mem _⟩,map_zero _⟩,section_value f⟩

def oddTangent (k I : Type*) [Field k] [Fintype I] [DecidableEq I] :
    Intrinsic.Tangent (N1 k I) ≃ₗ[k] (I → k) :=
  Intrinsic.recognize _ _ odd_kernel odd_onto

theorem odd_rank :
    Module.finrank k (Intrinsic.Tangent (N1 k I)) = Fintype.card I :=
  (oddTangent k I).finrank_eq.trans (Module.finrank_pi k)

#print axioms odd_rank
#print axioms odd_kernel
end Clifford
end HExt
end HigherReconstruction.Characteristic.K
