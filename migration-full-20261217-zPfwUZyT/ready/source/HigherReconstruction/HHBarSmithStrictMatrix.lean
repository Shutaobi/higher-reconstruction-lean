import HigherReconstruction.HHBarSmithMarkedMaster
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

namespace Tail
open KoszulModel (Plain)
open KoszulModel.SmithPi (End₀ E₀)
open Smith.Pack
open scoped Classical
variable {α β : I →₀ ℕ}
variable (T : Palette k I) (μ : List T.S → Letters k T.S)
/-! Strict unit on the literal matrix Taylor series, prior to any
choice of gauge. Positive-length tails in the unary unit vanish. -/
theorem phi_unit (s : T.StrictRight μ) : phi T μ [T.u] = 1 := by
  rw [phi,if_neg (by simp)]
  apply ev_ext T
  intro α a
  have e := extract_scalar α (1 : P k I)
  rw [CompletedDiagonalOperators.scalar,map_one] at e
  rw [ev_twist,ev_apply,e,LinearMap.smul_apply,Module.End.one_apply,coeff_one]
  by_cases z : α = 0
  · subst α
    rw [start,if_pos rfl,one_smul]
    change koszulSign k (T.g a + 1) • T.encode (μ [T.u,a]) = _
    rw [← map_smul,s.first,T.encode_single,one_smul]
  · rw [if_neg z,zero_smul]
    apply Finset.sum_eq_zero
    intro v hv
    have l : 0 < v.length :=
      List.length_pos_of_ne_nil (fun e => z ((mem_words.mp hv).symm.trans (by rw [e];rfl)))
    rw [s.higher,map_zero,smul_zero]
    · simp only [List.length_append,List.length_cons,List.length_map,List.length_nil]
      omega
    · simp

theorem phi_higher (s : T.StrictRight μ) (w : List T.S) (t : T.u ∈ w)
    (h : 2 ≤ w.length) : phi T μ w = 0 := by
  rw [phi,if_neg (List.ne_nil_of_mem t)]
  apply ev_ext T
  intro α a
  rw [ev_twist,map_zero]
  apply Finset.sum_eq_zero
  intro v _
  rw [s.higher,map_zero,smul_zero]
  · simp only [List.length_append,List.length_cons,List.length_map,List.length_nil]
    omega
  · simp [t]

end Tail
#print axioms Tail.phi_unit
#print axioms Tail.phi_higher
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K
