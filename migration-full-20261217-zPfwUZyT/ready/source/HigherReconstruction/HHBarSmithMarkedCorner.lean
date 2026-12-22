import HigherReconstruction.HHBarSmithMarkedCoeff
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
/-! The vertices of a marked word before commutativizing the formal variables. -/
def corner (w : List T.S) (v : List I) : End₀ k I :=
  operator T μ w (Smith.inputs T.axis v)

theorem at_basis (w : List T.S) (v : List I) (a : T.S) :
    corner T μ w v (Palette.down k I a.val) =
      koszulSign k (T.g a + 1) • T.encode (μ (w ++ [a] ++ v.map T.gen)) := by
  rw [corner,operator_on,T.gen_inputs,← BarTriangular.word_append,map_smul,taylor_word]
  cases w <;> rfl

theorem extract_twist (α : I →₀ ℕ) (w : List T.S) :
    extract α (twist T μ w) = collect α (corner T μ w) := by
  apply coeffs_ext
  intro i j
  rw [extract_entry,twist,entry,coeff_apply,series,piece,map_sum,enumerate,sum_entry]
  apply Finset.sum_congr rfl
  intro a _
  rw [coeff_monomial]
  split
  · rfl
  · simp [coeffs]

theorem parity_corner (s : Unfold.Parity T.g T.g 1 μ) (w : List T.S) (v : List I) :
    parity (corner T μ w v) = koszulSign k (degree T.g w + 1) • corner T μ w v := by
  have e := termwise T s w v.length v.get
  rw [tensor,List.ofFn_get] at e
  exact e

theorem extract_signed (s : Unfold.Parity T.g T.g 1 μ) (α : I →₀ ℕ) (w : List T.S) :
    extract α (parity (twist T μ w)) =
      collect α (fun v => parity (corner T μ w v)) := by
  rw [twist_grade T s,map_smul,extract_twist]
  simp only [parity_corner T μ s,collect,← Finset.smul_sum]

theorem extract_composite (s : Unfold.Parity T.g T.g 1 μ) (α : I →₀ ℕ)
    (p q : List T.S) :
    extract α (twist T μ p * parity (twist T μ q)) =
      collect α (fun v => chop v (fun l r => corner T μ p r * parity (corner T μ q l))) := by
  rw [extract_mul,gather_reverse α _ (fun v => parity (corner T μ q v))]
  exact Finset.sum_congr rfl fun _ _ =>
    congrArg₂ (· * ·) (extract_twist T μ _ _) (extract_signed T μ s _ _)

end Tail
#print axioms Tail.extract_twist
#print axioms Tail.extract_composite
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K
