import HigherReconstruction.OddRoofNormAction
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


namespace Action
variable {V G A : Type} [AddCommGroup V] [Module k V] [Group G] [Fintype G]
  [AddCommGroup A] [Module k A]

variable [CharZero k] (ρ : RightAction k G V)

theorem nz (k G : Type) [Field k] [CharZero k] [Group G] [Fintype G] :
    (Fintype.card G:k) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero

theorem range_orbit : LinearMap.range (orbit ρ) = stable ρ := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact orbit_fixed ρ y
  intro h
  refine ⟨(Fintype.card G:k)⁻¹ • x,?_⟩
  rw [map_smul,orbit_scale ρ h,inv_smul_smul₀ (nz k G)]

theorem ker_orbit : LinearMap.ker (orbit ρ) = differences ρ := by
  apply le_antisymm
  · intro x h
    have e := (differences ρ).smul_mem (Fintype.card G:k)⁻¹ (orbit_error ρ x)
    rw [LinearMap.mem_ker.mp h,sub_zero,inv_smul_smul₀ (nz k G)] at e
    exact e
  apply iSup_le
  intro g z hz
  obtain ⟨y,rfl⟩ := hz
  rw [LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.id_apply,map_sub,orbit_move,sub_self]

def transfer : (V ⧸ differences ρ) ≃ₗ[k] stable ρ :=
  (Submodule.quotEquivOfEq _ _ (ker_orbit ρ).symm).trans
    ((orbit ρ).quotKerEquivRange.trans (LinearEquiv.ofEq _ _ (range_orbit ρ)))

theorem transfer_mk (x : V) :
    (transfer ρ ((differences ρ).mkQ x)).val = ∑ g, ρ.act g x := orbit_apply ρ x

theorem transfer_symm (x : stable ρ) :
    (transfer ρ).symm x = (differences ρ).mkQ ((Fintype.card G:k)⁻¹ • x.val) := by
  apply (transfer ρ).injective
  rw [LinearEquiv.apply_symm_apply]
  apply Subtype.ext
  rw [transfer_mk,← orbit_apply,map_smul,orbit_scale ρ x.property,inv_smul_smul₀ (nz k G)]

def descend (f : V →ₗ[k] A) (h : ∀ g x, f (ρ.act g x) = f x) :
    (V ⧸ differences ρ) →ₗ[k] A :=
  (differences ρ).liftQ f (by
    apply iSup_le
    intro g z hz
    obtain ⟨y,rfl⟩ := hz
    rw [LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.id_apply,map_sub,h,sub_self])

def corestrict (f : V →ₗ[k] A) (h : ∀ g x, f (ρ.act g x) = f x) :
    stable ρ →ₗ[k] A :=
  (descend ρ f h).comp (transfer ρ).symm.toLinearMap

theorem corestrict_pair (f : V →ₗ[k] A) (h : ∀ g x, f (ρ.act g x) = f x) (x : V) :
    corestrict ρ f h (transfer ρ ((differences ρ).mkQ x)) = f x := by
  rw [corestrict,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
  rfl

theorem corestrict_fixed (f : V →ₗ[k] A) (h : ∀ g x, f (ρ.act g x) = f x) (x : stable ρ) :
    corestrict ρ f h x = (Fintype.card G:k)⁻¹ • f x.val := by
  rw [corestrict,LinearMap.comp_apply,LinearEquiv.coe_coe,transfer_symm,← map_smul]
  rfl

#print axioms range_orbit
#print axioms ker_orbit
#print axioms transfer_mk
#print axioms transfer_symm
#print axioms corestrict_pair
#print axioms corestrict_fixed
end Action
end Sym
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
