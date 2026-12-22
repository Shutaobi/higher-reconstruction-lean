import HigherReconstruction.HHBarSmithTailFormula
import HigherReconstruction.HHBarSmithLeadGauge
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

/-! Deduce the full reduction of (16) on all input labels and the
literal closed-point operator, not just the leading term. -/
namespace Tail
open KoszulModel (Plain)
open KoszulModel.SmithPi (reduce End₀)
variable (T : Palette k I) (μ : List T.S → Letters k T.S)

theorem origin : Graph.Origin T μ (phi T μ) := by
  intro w h j
  rw [phi,if_neg h,at_zero]

theorem phi_zero : phi T μ [] = 0 := by rw [phi,if_pos rfl]

theorem residue_d (hm : T.RightMinimal μ) :
    reduce k I (squifferential T μ) = 0 := by
  have e : (reduce k I (squifferential T μ)).comp T.encode = 0 := by
    apply Finsupp.lhom_ext
    intro i r
    rw [LinearMap.comp_apply,T.encode_single,map_smul,squifferential,at_zero,
      List.nil_append,hm.zero,smul_zero,map_zero,smul_zero,LinearMap.zero_apply]
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := T.evaluation.surjective x
  exact LinearMap.congr_fun e y

theorem residue_first (hm : T.RightMinimal μ) (i : T.S) :
    reduce k I (phi T μ [i]) = Algebra.lmul k _ (Palette.down k I i.val) := by
  have t : (reduce k I (phi T μ [i])).comp T.encode =
      (Algebra.lmul k _ (Palette.down k I i.val)).comp T.encode := by
    apply Finsupp.lhom_ext
    intro j r
    rw [LinearMap.comp_apply,LinearMap.comp_apply,T.encode_single,map_smul,map_smul,
      origin T μ [i] (by simp) j,List.cons_append,List.nil_append,hm.pair]
    exact congrArg (r • ·) (T.evaluation_times i j)
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := T.evaluation.surjective x
  exact LinearMap.congr_fun t y

theorem residue_vacuum (hm : T.StrictRight μ) (w : List T.S)
    (hw : 2 ≤ w.length) : reduce k I (phi T μ w) 1 = 0 := by
  have x := origin T μ w (by rintro rfl; simp at hw) T.u
  have a : Palette.down k I T.u.val = 1 :=
    (T.evaluation_single _).symm.trans T.evaluation_unit
  rw [a,hm.higher _ (by simp only [List.length_append,List.length_singleton]; omega)
    (by simp),smul_zero,map_zero] at x
  exact x

end Tail
#print axioms Tail.origin
#print axioms Tail.residue_d
#print axioms Tail.residue_first
#print axioms Tail.residue_vacuum
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K
