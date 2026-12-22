import HigherReconstruction.HHBarCharResidualClifford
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

def coeffQ (α : k) (i : I) (x : ordinary k I) := α⁻¹ • parity (lower k i x)
def coeffU (α : k) (i : I) (x : ordinary k I) := x - coeffQ α i x * generator α i

theorem extractQ {z : ordinary k I} (ha : α ≠ 0) (hx : x ∈ Base k y w (some i) n)
    (hz : z ∈ Base k y w (some i) (n-1)) :
    coeffQ α i (x + z * generator α i) = z := by
  rw [coeffQ,map_add,hx.2 _ (square_axis rfl),zero_add,lower_gen α hz,coeff_smul α,map_smul,
    parity_twice,← coeff_smul,inv_smul_smul₀ ha]

theorem extractU {z : ordinary k I} (ha : α ≠ 0) (hx : x ∈ Base k y w (some i) n)
    (hz : z ∈ Base k y w (some i) (n-1)) :
    coeffU α i (x + z * generator α i) = x := by
  rw [coeffU,extractQ ha hx hz,add_sub_cancel_right]

namespace Layout
variable (L : Layout B (some i))
include L

theorem q_body (α : k) (hx : x ∈ part k y w (some i) n) :
    coeffQ α i x ∈ Base k y w (some i) (n-1) :=
  (Base k y w (some i) (n-1)).smul_mem α⁻¹ (parity_base (L.peel_body hx))

theorem u_body (ha : α ≠ 0) (hx : x ∈ part k y w (some i) n) :
    coeffU α i x ∈ Base k y w (some i) n := by
  have h := L.q_body α hx
  refine L.body_iff.mpr ⟨(part k y w (some i) n).sub_mem hx (L.times_gen α h),fun j e => ?_⟩
  rw [Option.some.inj e,coeffU,map_sub,lower_gen α h,coeffQ,
    show parity (α⁻¹ • parity (lower k i x)) = α⁻¹ • lower k i x by
      rw [coeff_smul,map_smul,parity_twice,coeff_smul],
    smul_inv_smul₀ ha,sub_self]

/-- Normal form x + yq expressed on the right, as in a ⊗ c ↦ p₀ a c p₀.
The inverse is the signed commutator with εᵢ followed by α⁻¹. -/
def split (α : k) (ha : α ≠ 0) (n : ℤ) :
    (Base k y w (some i) n × Base k y w (some i) (n-1)) ≃ₗ[k]
    part k y w (some i) n where
  toFun z := ⟨z.1.val + z.2.val * generator α i,
    (part k y w (some i) n).add_mem (L.body_iff.mp z.1.property).1
      (L.times_gen α z.2.property)⟩
  invFun x := (⟨_,L.u_body ha x.property⟩,⟨_,L.q_body α x.property⟩)
  left_inv z := Prod.ext (Subtype.ext (extractU ha z.1.property z.2.property))
    (Subtype.ext (extractQ ha z.1.property z.2.property))
  right_inv x := Subtype.ext (sub_add_cancel x.val _)
  map_add' x z := by
    apply Subtype.ext
    change x.1.val + z.1.val + (x.2.val + z.2.val)*generator α i =
      (x.1.val + x.2.val * generator α i) + (z.1.val + z.2.val * generator α i)
    rw [add_mul]
    abel
  map_smul' a x := by
    apply Subtype.ext
    change a • x.1.val + (a • x.2.val)*generator α i =
      a • (x.1.val + x.2.val * generator α i)
    simp only [coeff_smul,smul_add,smul_mul_assoc]

#print axioms split
#print axioms extractQ
end Layout


end Residual
end Axis
end HigherReconstruction.Characteristic.K
