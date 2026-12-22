import HigherReconstruction.OddRoofNormPair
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


structure RightAction (k G V : Type) [Field k] [Group G] [AddCommGroup V] [Module k V] where
  act : G → V →ₗ[k] V
  one : ∀ x, act 1 x = x
  mul : ∀ g h x, act (g*h) x = act h (act g x)

namespace Action
variable {V G : Type} [AddCommGroup V] [Module k V] [Group G]
variable (ρ : RightAction k G V)

def differences : Submodule k V := ⨆ g : G, LinearMap.range (LinearMap.id - ρ.act g)

def stable : Submodule k V := ⨅ g : G, LinearMap.ker (LinearMap.id - ρ.act g)

theorem difference_mem (g : G) (x : V) : x - ρ.act g x ∈ differences ρ := by
  apply (le_iSup (fun g => LinearMap.range (LinearMap.id - ρ.act g)) g :
    LinearMap.range (LinearMap.id - ρ.act g) ≤ differences ρ)
  exact ⟨x,rfl⟩

theorem stable_iff (x : V) : x ∈ stable ρ ↔ ∀ g, ρ.act g x = x := by
  simp only [stable,Submodule.mem_iInf,LinearMap.mem_ker,LinearMap.sub_apply,
    LinearMap.id_apply,sub_eq_zero]
  exact ⟨fun h g => (h g).symm,fun h g => (h g).symm⟩

variable [Fintype G]

def orbit : V →ₗ[k] V := ∑ g, ρ.act g

theorem orbit_apply (x : V) : orbit ρ x = ∑ g, ρ.act g x := by
  rw [orbit,LinearMap.sum_apply]

theorem orbit_fixed (x : V) : orbit ρ x ∈ stable ρ := by
  rw [stable_iff]
  intro g
  rw [orbit_apply,map_sum]
  exact Fintype.sum_equiv (Equiv.mulRight g) _ _ (fun h => (ρ.mul h g x).symm)

theorem orbit_move (g : G) (x : V) : orbit ρ (ρ.act g x) = orbit ρ x := by
  rw [orbit_apply,orbit_apply]
  exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun h => (ρ.mul g h x).symm)

theorem orbit_scale {x : V} (h : x ∈ stable ρ) :
    orbit ρ x = (Fintype.card G:k) • x := by
  rw [orbit_apply]
  simp only [(stable_iff ρ x).mp h,sum_const,card_univ,Nat.cast_smul_eq_nsmul]

theorem orbit_error (x : V) :
    (Fintype.card G:k) • x - orbit ρ x ∈ differences ρ := by
  rw [Nat.cast_smul_eq_nsmul,← card_univ,← sum_const,orbit_apply,← sum_sub_distrib]
  exact Submodule.sum_mem _ (fun g _ => difference_mem ρ g x)

#print axioms difference_mem
#print axioms stable_iff
#print axioms orbit_fixed
#print axioms orbit_move
#print axioms orbit_scale
#print axioms orbit_error
end Action
end Sym
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
