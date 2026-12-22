import HigherReconstruction.HHBarFoldOperators
import HigherReconstruction.HHBarCharEdges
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
/-! Taylor coefficients on arbitrary matrices, including mixed parity.
Smith's right-counted convention places the binary sign on the *second*
input. The unary sign is applied before taking the commutator. -/
open HigherReconstruction.Characteristic.Unfold.Smith (adjust)
open HigherReconstruction.Characteristic.DiagonalBar (letter_ind letter₀)
open HigherReconstruction.BarTriangular (letter letter_single word_append)
open HigherReconstruction.BarVariation (taylor taylor_word)

def differential (b : I → P k I) : Module.End k (Plain k I) where
  toFun z := delta (smithD b) z
  map_add' x y := map_add _ _ _
  map_smul' a x := by
    rw [RingHom.id_apply,plain_smul,plain_smul,map_smul]

def sgn (k I : Type*) [Field k] [Fintype I] [DecidableEq I] : Module.End k (Plain k I) where
  toFun z := parity z
  map_add' x y := map_add _ _ _
  map_smul' a x := by
    rw [RingHom.id_apply,plain_smul,plain_smul,map_smul]

theorem scale_l (a : k) (x y : Plain k I) : (a • x) * y = a • (x*y) := by
  rw [plain_smul,plain_smul,smul_mul_assoc]

theorem scale_r (a : k) (x y : Plain k I) : x * (a • y) = a • (x*y) := by
  rw [plain_smul,plain_smul,mul_smul_comm]

theorem unary_all (b : I → P k I) (x : Letters k (Label k I)) :
    matrices k I (unary (raw b) x) = differential b (matrices k I x) := by
  induction x using letter_ind with
  | zero => simp
  | add _ _ a c => rw [map_add,map_add,a,c,map_add,map_add]
  | smul _ _ a => rw [map_smul,map_smul,a,map_smul,map_smul]
  | basis i =>
    rw [letter₀,unary_single]
    exact matrices_d b i

theorem right_one (b : I → P k I) (x : Letters k (Label k I)) :
    matrices k I (taylor (adjust g (raw b)) (BarTriangular.letter x)) =
      differential b (sgn k I (matrices k I x)) := by
  induction x using letter_ind with
  | zero => simp
  | add _ _ a c => rw [map_add,map_add,map_add,a,c,map_add,map_add,map_add]
  | smul _ _ a => rw [map_smul,map_smul,map_smul,a,map_smul,map_smul,map_smul]
  | basis i =>
    rw [letter₀,letter_single,one_smul,taylor_word]
    exact matrices_right_d b i

theorem right_two (b : I → P k I) (x y : Letters k (Label k I)) :
    matrices k I (taylor (adjust g (raw b)) (BarTriangular.letter x * BarTriangular.letter y)) =
      matrices k I x * sgn k I (matrices k I y) := by
  induction x using letter_ind with
  | zero => simp
  | add _ _ a c => rw [map_add,add_mul,map_add,map_add,a,c,map_add,add_mul]
  | smul _ _ a => rw [map_smul,smul_mul_assoc,map_smul,map_smul,a,map_smul,scale_l]
  | basis i =>
    induction y using letter_ind with
    | zero => simp
    | add _ _ a c => rw [map_add,mul_add,map_add,map_add,a,c,map_add,map_add,mul_add]
    | smul _ _ a => rw [map_smul,mul_smul_comm,map_smul,map_smul,a,map_smul,map_smul,scale_r]
    | basis j =>
      rw [letter₀,letter₀,letter_single,letter_single,one_smul,one_smul,
        ← BarTriangular.word_append,taylor_word]
      exact matrices_right_mul b i j

#print axioms unary_all
#print axioms right_one
#print axioms right_two
end KoszulModel
end HExt
end HigherReconstruction.Characteristic.K
