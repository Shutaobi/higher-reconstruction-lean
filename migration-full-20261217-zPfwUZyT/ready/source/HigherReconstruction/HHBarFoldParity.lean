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
/-! Recover the support parity from the graded operator identity.
This step uses the distinction between 1 and −1. -/
open HigherReconstruction.Characteristic.DiagonalBar (letter_ind letter₀)
open HigherReconstruction.BarTriangular (degree)
variable {A : Type*}

theorem matrix_component (x : Letters k (Label k I)) (a : Label k I) :
    (matrices k I).symm (parity (matrices k I x)) a =
      koszulSign k (g a+1) * x a := by
  induction x using letter_ind with
  | zero => simp
  | add _ _ c d => rw [map_add,map_add,map_add,Finsupp.add_apply,Finsupp.add_apply,c,d,mul_add]
  | smul r i c =>
    have h (u : Plain k I) : parity (r • u) = r • parity u := by
      rw [plain_smul,plain_smul,map_smul]
    rw [map_smul,h,map_smul,Finsupp.smul_apply,c,Finsupp.smul_apply,smul_eq_mul,smul_eq_mul,
      mul_left_comm]
  | basis i =>
    change (matrices k I).symm (parity (atom i)) a =
      koszulSign k (g a+1) * Finsupp.single i (1:k) a
    rw [atom_parity,map_smul,atom,LinearEquiv.symm_apply_apply,Finsupp.smul_apply,smul_eq_mul]
    by_cases e : i=a
    · rw [e]
    · rw [Finsupp.single_eq_of_ne (Ne.symm e),mul_zero,mul_zero]

theorem sign_detect [CharZero k] (h : koszulSign k (n+1) = koszulSign k (p+1)) :
    n ≡ p [ZMOD 2] := by
  unfold koszulSign at h
  change n%2 = p%2
  split at h <;> split at h <;> first | omega | norm_num at h

theorem detect_degree [CharZero k] (z : Plain k I) (e : parity z = twist (n+1) z) :
    ∀ a ∈ ((matrices k I).symm z).support, g a ≡ n [ZMOD 2] := by
  intro a ha
  have h := matrix_component ((matrices k I).symm z) a
  rw [LinearEquiv.apply_symm_apply,e,twist_sign (k:=k),map_smul,Finsupp.smul_apply,
    smul_eq_mul] at h
  exact sign_detect (mul_right_cancel₀ (Finsupp.mem_support_iff.mp ha) h.symm)

def coordinates (f : List A → Plain k I) (w : List A) :=
  (matrices k I).symm (f w)

theorem coordinates_parity [CharZero k] {h : A → ℤ} {f : List A → Plain k I}
    (hf : ∀ w, parity (f w) = twist (degree h w + 1) (f w)) :
    Parity h g 0 (coordinates f) := by
  intro w
  rw [add_zero]
  exact detect_degree _ (hf w)

#print axioms matrix_component
#print axioms coordinates_parity
end KoszulModel
end HExt
end HigherReconstruction.Characteristic.K
