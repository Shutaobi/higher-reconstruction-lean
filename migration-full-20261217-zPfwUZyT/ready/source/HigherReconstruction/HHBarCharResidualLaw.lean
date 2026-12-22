import HigherReconstruction.HHBarCharResidualSplit
import HigherReconstruction.HHBarCharResidualSeparate
noncomputable section
namespace HigherReconstruction.Characteristic.K
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary

universe u v w
variable {k : Type u} {I : Type v} {J : Type w} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I}
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
variable {F : P k I} {n : ℤ}
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 125000
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone
variable {T : Finset I}
open FormalCoordinateErasure FormalSeriesPartial

open DiagonalRegularCoefficients
namespace Axis

variable {S U : Finset I} {i : I} {x y : ordinary k I} {p q : ℤ}

namespace Residual
open Hyper
variable {a r s t : I}
set_option linter.unusedSectionVars false

open ExteriorCoordinates

variable {g : I → Option I}

variable {y w : J → I} {o : Option I}
variable [Fintype J] {B : Blocks T b y w}
local notation "j₀" => (fun _ : J => false)

variable {α : k}

/-- The q term acts on the right and crosses only the leftmost body of
the next factor. The q² term has the sign dictated by that crossing. -/
theorem clifford_product {v z t : ordinary k I} (ha : α*α = -1)
    (hz : z ∈ Base k y w (some i) n) (ht : t ∈ Base k y w (some i) (n-1)) :
    (x + v * generator α i) * (z + t * generator α i) =
    (x*z + uPow k I 1 • (v*parity t)) +
      (x*t + v*parity z) * generator α i := by
  have a : v * generator α i * z = v * parity z * generator α i := by
    rw [mul_assoc,generator_comm α hz,← mul_assoc]
  have b : v * generator α i * (t * generator α i) =
      uPow k I 1 • (v*parity t) := by
    rw [← mul_assoc,mul_assoc v _ t,generator_comm α ht,← mul_assoc v _ _,
      mul_assoc,complex_square ha,mul_smul_comm,mul_one]
  rw [add_mul,mul_add,mul_add,a,b,add_mul,mul_assoc x t]
  abel

namespace Layout
variable (L : Layout B (some i))
include L

theorem clifford_d (α : k) (x z : ordinary k I) :
    delta (D b) (x + z * generator α i) =
      delta (D b) x + delta (D b) z * generator α i := by
  rw [map_add,delta_mul,L.generator_d,mul_zero,add_zero]

theorem clifford_base_d (α : k) {z : ordinary k I}
    (hx : x ∈ Base k y w (some i) n) (hz : z ∈ Base k y w (some i) (n-1)) :
    let E := axes y w (some i)
    let d := delta (baseD E (adapt E b))
    delta (D b) (x + z * generator α i) = d x + d z * generator α i := by
  rw [L.clifford_d,L.delta_base (L.body_iff.mp hx).1,L.delta_base (L.body_iff.mp hz).1]

theorem base_diff [CharZero k] (hx : x ∈ Base k y w (some i) n) :
    delta (D b) x ∈ Base k y w (some i) (n+1) := by
  rw [L.delta_base (L.body_iff.mp hx).1]
  rw [Base,body_core] at hx ⊢
  exact core_delta (base_mem (adapted _ _)) hx

#print axioms clifford_product
#print axioms clifford_base_d
#print axioms base_diff
end Layout


end Residual
end Axis
end HigherReconstruction.Characteristic.K
