import HigherReconstruction.HHBarAtOneEq4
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
/-! Arity one of the actual signed equation gives a closed matrix.
The input is the usual endomorphism commutator, not an ungraded
commutator or a zero-differential approximation. -/
open HigherReconstruction.Characteristic.DiagonalBar (letter_ind letter₀)
open HigherReconstruction.Characteristic.Unfold.Smith (suffixAt)
open HigherReconstruction.BarVariation (insertionSites)
open HigherReconstruction.BarTriangular (cuts degree)
variable {A : Type*} {h : A → ℤ} {m : List A → Letters k A} {f : List A → Plain k I}

theorem MatrixEq4.at_letter (e : MatrixEq4 b h m f) (hm : ∀ a, m [a] = 0) (a : A) :
    differential b (sgn k I (f [a])) = 0 := by
  have t := e [a]
  rw [show insertionSites [a] = [([],[a],[])] from rfl,show cuts [a] = [[[a]]] from rfl] at t
  simpa [suffixAt,hm,localOp] using t.symm

theorem MatrixEq4.closed (e : MatrixEq4 b h m f) (hm : ∀ a, m [a] = 0)
    (hf : ∀ w, parity (f w) = twist (degree h w + 1) (f w)) (z : Letters k A) :
    differential b (firstMatrix f z) = 0 := by
  induction z using letter_ind with
  | zero => simp
  | add _ _ a c => rw [map_add,map_add,a,c,zero_add]
  | smul _ _ a => rw [map_smul,map_smul,a,smul_zero]
  | basis a =>
    rw [letter₀,firstMatrix_one]
    have ha := e.at_letter hm a
    change differential b (parity (f [a])) = 0 at ha
    rw [hf,twist] at ha
    split at ha
    · exact ha
    · rwa [map_neg,neg_eq_zero] at ha

/-- Noncircular Taylor input over the literal matrix target. -/
structure Direct (b : I → P k I) (h : A → ℤ) (m : List A → Letters k A) where
  F : List A → Plain k I
  zero : F [] = 0
  grade : ∀ w, parity (F w) = twist (degree h w + 1) (F w)
  signed : MatrixEq4 b h m F

theorem Direct.chain (U : Direct b h m) (hm : ∀ a, m [a] = 0) (x : Letters k A) :
    differential b (firstMatrix U.F x) = 0 := U.signed.closed hm U.grade x

#print axioms MatrixEq4.at_letter
#print axioms Direct.chain
end KoszulModel
end HExt
end HigherReconstruction.Characteristic.K
