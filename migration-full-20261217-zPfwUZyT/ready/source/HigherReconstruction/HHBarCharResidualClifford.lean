import HigherReconstruction.HHBarCharResidualSquare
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

abbrev Base (k : Type*) [Field k] (y w : J → I) (o : Option I) (n : ℤ) :=
  body k (axes y w o) (axes y w o) n

def generator (α : k) (i : I) : ordinary k I := α • e₁₂ k i i

theorem square_root_ne {α : k} (h : α * α = -1) : α ≠ 0 := by
  rintro rfl
  rw [zero_mul,zero_eq_neg] at h
  exact one_ne_zero h

theorem complex_square {α : k} (ha : α*α = -1) (i : I) :
    generator α i * generator α i = uPow k I 1 • (1 : ordinary k I) := by
  have e : (α • e₁₂ k i i)*(α • e₁₂ k i i) = α • (α • (e₁₂ k i i*e₁₂ k i i)) := by
    simp only [coeff_smul]
    rw [smul_mul_assoc,mul_smul_comm]
  rw [generator,e,smul_smul,ha,neg_one_smul,raw_square,neg_neg]

theorem generator_odd (α : k) (i : I) : parity (generator α i) = -generator α i := by
  have e : parity (e₁₂ k i i) = -e₁₂ k i i := by
    rw [parity_twist 1 _ (good12 k i (T:=∅) (Finset.notMem_empty i)).1]
    rfl
  rw [generator,coeff_smul,map_smul,e,smul_neg]

theorem parity_base (hx : x ∈ Base k y w o n) : parity x ∈ Base k y w o n := by
  rw [parity_twist n _ hx.1.1]
  unfold DiagonalWeights.twist
  split
  · exact hx
  · exact (Base k y w o n).neg_mem hx

/-- qx = (−1)^|x| xq, at operator level. -/
theorem generator_comm (α : k) (hx : x ∈ Base k y w (some i) n) :
    generator α i * x = parity x * generator α i := by
  have e : delta (e₁₂ k i i) x = 0 := by
    rw [negative,(hx.1.2 i (square_axis rfl)).1,hx.2 i (square_axis rfl),smul_zero,sub_zero]
  rw [delta_apply,sub_eq_zero] at e
  rw [generator,coeff_smul,smul_mul_assoc,mul_smul_comm,e]

theorem lower_gen (α : k) (hx : x ∈ Base k y w (some i) n) :
    lower k i (x * generator α i) = α • parity x := by
  rw [lower,delta_mul,show delta (rise k i) x=0 from hx.2 _ (square_axis rfl),
    zero_mul,zero_add,generator,coeff_smul,map_smul,
    show delta (rise k i) (e₁₂ k i i) = 1 from raw_lower k i,
    mul_smul_comm,mul_one,coeff_smul]

namespace Layout
variable (L : Layout B (some i))
include L

theorem generator_mem (α : k) : generator α i ∈ part k y w (some i) 1 :=
  (part k y w (some i) 1).smul_mem α L.raw

theorem generator_d (α : k) : delta (D b) (generator α i) = 0 := by
  rw [generator,coeff_smul,map_smul,L.raw_d,smul_zero]

theorem times_gen (α : k) (h : x ∈ Base k y w (some i) (n-1)) :
    x * generator α i ∈ part k y w (some i) n := by
  have e := part_mul (L.body_iff.mp h).1 (L.generator_mem α)
  rwa [sub_add_cancel] at e

#print axioms complex_square
#print axioms generator_comm
#print axioms generator_d
end Layout


end Residual
end Axis
end HigherReconstruction.Characteristic.K
