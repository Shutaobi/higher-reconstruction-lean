import HigherReconstruction.OddRoofSymOrder
import Mathlib.LinearAlgebra.Isomorphisms
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
namespace LaurentRoof

namespace PolyComparison.Flow
open Finset
open DiscChart
variable {P : Palette k I} {o : Weight.Labels I} {W : ℕ}

open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open Weight (Key wt)
namespace Grid
open scoped Classical
variable {p q r s : ℤ} {x : LP k I} {u v : Word k I}
variable {js ks : List (Key I)} {j : Key I}

namespace Sym
open Equiv
variable {n : ℕ} {i j u₀ v₀ : Fin n} {π : Equiv.Perm (Fin n)}
  {d : Fin n → ℤ} {X : Fin n → Key I} {R : Table P}


namespace Norm
open Submodule
variable {V : Type} [AddCommGroup V] [Module k V]

def total (τ : V →ₗ[k] V) : V →ₗ[k] V := LinearMap.id + τ
def relations (τ : V →ₗ[k] V) := LinearMap.range (LinearMap.id - τ)
def fixedSpace (τ : V →ₗ[k] V) := LinearMap.ker (LinearMap.id - τ)

theorem fixed_iff (τ : V →ₗ[k] V) (x : V) :
    x ∈ fixedSpace τ ↔ τ x = x := by
  rw [fixedSpace,LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.id_apply,sub_eq_zero,
    eq_comm]

theorem total_mem {τ : V →ₗ[k] V} (h : Function.Involutive τ) (x : V) :
    total τ x ∈ fixedSpace τ := by
  rw [fixed_iff,total,LinearMap.add_apply,LinearMap.id_apply,map_add,h,add_comm]

variable [CharZero k]

theorem halves (k : Type) [Field k] [CharZero k] {V : Type} [AddCommGroup V]
    [Module k V] (x : V) : (2:k)⁻¹ • (x + x) = x := by
  rw [← two_smul k x,inv_smul_smul₀ (by norm_num : (2:k) ≠ 0)]

theorem range_total {τ : V →ₗ[k] V} (h : Function.Involutive τ) :
    LinearMap.range (total τ) = fixedSpace τ := by
  ext x
  constructor
  · rintro ⟨x,rfl⟩
    exact total_mem h x
  intro hx
  refine ⟨(2:k)⁻¹ • x,?_⟩
  rw [map_smul,total,LinearMap.add_apply,LinearMap.id_apply,(fixed_iff τ x).mp hx,halves]

theorem ker_total {τ : V →ₗ[k] V} (h : Function.Involutive τ) :
    LinearMap.ker (total τ) = relations τ := by
  ext x
  rw [LinearMap.mem_ker,total,LinearMap.add_apply,LinearMap.id_apply]
  constructor
  · intro hx
    have e : τ x = -x := eq_neg_of_add_eq_zero_right hx
    refine ⟨(2:k)⁻¹ • x,?_⟩
    rw [map_smul,LinearMap.sub_apply,LinearMap.id_apply,e,sub_neg_eq_add,halves]
  rintro ⟨y,rfl⟩
  rw [LinearMap.sub_apply,LinearMap.id_apply,map_sub,h]
  abel

/-- The unnormalized sum, not the Reynolds average. -/
def transfer (τ : V →ₗ[k] V) (h : Function.Involutive τ) :
    (V ⧸ relations τ) ≃ₗ[k] fixedSpace τ :=
  (Submodule.quotEquivOfEq _ _ (ker_total h).symm).trans
    ((total τ).quotKerEquivRange.trans (LinearEquiv.ofEq _ _ (range_total h)))

theorem transfer_mk (τ : V →ₗ[k] V) (h : Function.Involutive τ) (x : V) :
    (transfer τ h ((relations τ).mkQ x)).val = x + τ x := rfl

theorem transfer_symm (τ : V →ₗ[k] V) (h : Function.Involutive τ) (x : fixedSpace τ) :
    (transfer τ h).symm x = (relations τ).mkQ ((2:k)⁻¹ • x.val) := by
  apply (transfer τ h).injective
  rw [LinearEquiv.apply_symm_apply]
  apply Subtype.ext
  rw [transfer_mk,map_smul,(fixed_iff τ _).mp x.property,← smul_add,halves]

#print axioms total_mem
#print axioms range_total
#print axioms ker_total
#print axioms transfer_mk
#print axioms transfer_symm
end Norm
end Sym
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
