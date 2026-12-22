import HigherReconstruction.HHBarFoldParity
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


open Axis Axis.Residual DiagonalEnriched
open HigherReconstruction.BarCoderivation (koszulSign)
open HigherReconstruction.BarTriangular (Letters Words word expand)
open HigherReconstruction.HHBarMap (unary unary_single)
open HigherReconstruction.Characteristic.Unfold (Parity Fiber Bucket)
namespace KoszulModel
variable {d : Bool} {x y : ordinary k I}
set_option maxRecDepth 3500
/-! Matrix-valued Taylor series and the first component before
choosing any coordinates on the target. -/
open HigherReconstruction.Characteristic.DiagonalBar (word_ind letter_ind letter₀)
open HigherReconstruction.BarVariation (taylor taylor_word)
variable {A : Type*} (f : List A → Plain k I)

def evaluate : Words k A →ₗ[k] Plain k I :=
  Finsupp.linearCombination k (fun w => f (FreeMonoid.toList w))

theorem evaluate_word (w : List A) :
    evaluate f (BarTriangular.word w) = f w := by
  change (Finsupp.linearCombination k (fun v : FreeMonoid A => f (FreeMonoid.toList v)))
    (Finsupp.single (FreeMonoid.ofList w) (1:k)) = f w
  rw [Finsupp.linearCombination_single,one_smul]; rfl

def firstMatrix : Letters k A →ₗ[k] Plain k I :=
  Finsupp.linearCombination k fun a => f [a]

theorem firstMatrix_one (a : A) : firstMatrix f (Finsupp.single a 1) = f [a] := by
  simp [firstMatrix]

theorem proj_left (hf : f [] = 0) (z : Words k A) :
    matrices k I (taylor (coordinates f) z) = evaluate f z := by
  induction z using word_ind with
  | zero => simp
  | add _ _ a b => rw [map_add,map_add,a,b,map_add]
  | smul _ _ a => rw [map_smul,map_smul,a,map_smul]
  | basis w =>
    rw [taylor_word,evaluate_word]
    cases w with
    | nil => exact (map_zero _).trans hf.symm
    | cons => exact LinearEquiv.apply_symm_apply _ _

theorem first_coordinates (z : Letters k A) :
    matrices k I (unary (coordinates f) z) = firstMatrix f z := by
  induction z using letter_ind with
  | zero => simp
  | add _ _ a b => rw [map_add,map_add,a,b,map_add]
  | smul _ _ a => rw [map_smul,map_smul,a,map_smul]
  | basis i =>
    rw [letter₀,unary_single,firstMatrix_one,coordinates,LinearEquiv.apply_symm_apply]

#print axioms evaluate_word
#print axioms proj_left
#print axioms first_coordinates
end KoszulModel
end HExt
end HigherReconstruction.Characteristic.K
