import HigherReconstruction.OddRoofPowerCotensor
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


namespace Power
variable {A V : Type} [AddCommGroup V] [Module k V]

namespace Slice
variable {a b : ℕ}

def prepend (t : A) (Y : Fin b → A) : Fin (1+b) → A :=
  Fin.append (fun _ : Fin 1 => t) Y

theorem prefix_list (t : A) (Y : Fin b → A) :
    List.ofFn (prepend t Y) = t :: List.ofFn Y := by
  rw [prepend,List.ofFn_fin_append]
  simp

theorem prefix_left (t : A) (Y : Fin b → A) :
    left (prepend t Y) = fun _ : Fin 1 => t := by
  funext i
  exact Fin.append_left (fun _ : Fin 1 => t) Y i

theorem prefix_right (t : A) (Y : Fin b → A) : right (prepend t Y) = Y := by
  funext i
  exact Fin.append_right (fun _ : Fin 1 => t) Y i

theorem prefix_perm (t : A) (Y : Fin b → A) (σ : Equiv.Perm (Fin b)) :
    prepend t Y ∘ join 1 σ = prepend t (Y ∘ σ) := by
  rw [← Fin.append_castAdd_natAdd (f:=prepend t Y ∘ join 1 σ)]
  change Fin.append (left (prepend t Y ∘ join 1 σ)) (right (prepend t Y ∘ join 1 σ)) = _
  rw [join_left,join_right,prefix_left,prefix_right]
  rfl

omit [Fintype I] [DecidableEq I] in
theorem polarized_move (k : Type) [Field k] [CharZero k]
    (X : Fin n → Key I) (σ : Equiv.Perm (Fin n)) :
    orientation k X σ • polarized k (X ∘ σ) = polarized k X := by
  apply Subtype.ext
  rw [Submodule.coe_smul_of_tower,polarized_sum,polarized_sum,← orbit_word,← orbit_word,
    ← map_smul,← act_word,Action.orbit_move]

omit [Fintype I] [DecidableEq I] in
theorem polarized_prefix (k : Type) [Field k] [CharZero k] (t : Key I)
    (Y : Fin b → Key I) (σ : Equiv.Perm (Fin b)) :
    orientation k Y σ • polarized k (prepend t (Y ∘ σ)) = polarized k (prepend t Y) := by
  have e := polarized_move k (prepend t Y) (join 1 σ)
  rw [prefix_perm,join_sign,orient_id,one_mul,prefix_right] at e
  exact e

#print axioms prefix_list
#print axioms prefix_left
#print axioms prefix_right
#print axioms prefix_perm
#print axioms polarized_move
#print axioms polarized_prefix
end Slice
end Power
end Sym
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
