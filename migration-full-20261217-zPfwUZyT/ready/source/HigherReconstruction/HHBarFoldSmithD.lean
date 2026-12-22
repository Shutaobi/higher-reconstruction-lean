import HigherReconstruction.HHBarFoldSwap
import HigherReconstruction.HHBarFoldPair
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


open Axis Axis.Residual DiagonalEnriched
open HigherReconstruction.BarCoderivation (koszulSign)
open HigherReconstruction.BarTriangular (Letters Words word expand)
open HigherReconstruction.HHBarMap (unary unary_single)
open HigherReconstruction.Characteristic.Unfold (Parity Fiber Bucket)
namespace KoszulModel
variable {d : Bool} {x y : ordinary k I}
set_option maxRecDepth 3500
/-! Smith (arXiv:1910.01096v3, §2.3) uses the differential
−(z∧ + ι_b). Our parity representative has ι_z + b∧ before exchange.
Both differentials square to the *same* formal potential, including
when its critical locus is nonisolated. -/
open AxisSwap

def smithD (b : I → P k I) : Plain k I :=
  -(wedge (R:=P k I) (fun i : I => (X i : P k I)) + contract (rowAll b))

def swap (k I : Type*) [Field k] [Fintype I] [DecidableEq I] :
    Plain k I ≃ₐ[P k I] Plain k I :=
  (signed (P k I) I).equiv

theorem swap_D (b : I → P k I) : swap k I (plainD b) = smithD b := by
  rw [swap,plainD,factorization,map_add,signed_C,signed_W,smithD,neg_add]

theorem swap_parity (z : Plain k I) :
    swap k I (parity z) = parity (swap k I z) := ((signed (P k I) I).parity_eq z).symm

theorem swap_scale (a : k) (z : Plain k I) : swap k I (a • z) = a • swap k I z := by
  rw [plain_smul,plain_smul,map_smul]

theorem smithD_odd (b : I → P k I) : parity (smithD b) = -smithD b := by
  rw [← swap_D,← swap_parity,plainD,factorization_odd,map_neg]

theorem smithD_square (hb : Splits F b) :
    smithD b * smithD b = CompletedDiagonalOperators.scalar F := by
  rw [← swap_D,← map_mul,plainD_square hb,CompletedDiagonalOperators.scalar,AlgEquiv.commutes]

theorem smithD_compatible (hb : Splits F b) (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) :
    (∀ i, constantCoeff (b i) = 0) ∧ parity (smithD b) = -smithD b ∧
    smithD b * smithD b = CompletedDiagonalOperators.scalar F ∧
    ∀ z : Plain k I, delta (smithD b) (delta (smithD b) z) = 0 :=
  ⟨minimal_split hb (nonlinear_origin h),smithD_odd b,smithD_square hb,
    fun z => delta_square_of_scalar _ z _ (smithD_odd b) (smithD_square hb)⟩

theorem swap_delta (b : I → P k I) (z : Plain k I) :
    swap k I (delta (plainD b) z) = delta (smithD b) (swap k I z) := by
  rw [CompletedDiagonalOperators.delta_apply,map_sub,map_mul,map_mul,swap_D,
    swap_parity,CompletedDiagonalOperators.delta_apply]

def specialize (k I : Type*) [Field k] [Fintype I] [DecidableEq I] :
    ordinary k I →+* Plain k I :=
  (swap k I).toRingEquiv.toRingHom.comp (lower k I)

theorem specialize_apply (x : ordinary k I) :
    specialize k I x = swap k I (lower k I x) := rfl

theorem specialize_u (i : ℤ) (x : ordinary k I) :
    specialize k I (uPow k I i • x) = specialize k I x := by
  rw [specialize_apply,lower_u,specialize_apply]

theorem specialize_D (b : I → P k I) : specialize k I (D b) = smithD b := by
  rw [specialize_apply,lower_D,swap_D]

theorem specialize_delta (b : I → P k I) (x : ordinary k I) :
    specialize k I (delta (D b) x) = delta (smithD b) (specialize k I x) := by
  rw [specialize_apply,lower_delta,swap_delta,specialize_apply]

#print axioms swap_D
#print axioms smithD_compatible
#print axioms specialize_u
#print axioms specialize_D
#print axioms specialize_delta
end KoszulModel
end HExt
end HigherReconstruction.Characteristic.K
