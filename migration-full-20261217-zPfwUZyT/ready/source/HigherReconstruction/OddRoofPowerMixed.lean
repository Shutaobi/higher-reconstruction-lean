import HigherReconstruction.OddRoofPowerRows
import HigherReconstruction.OddRoofSymContact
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

variable [CharZero k]

theorem full_normalization (R : Table P) (X : Fin n → Key I) :
    rowMap R n (polarized k X).val = (n.factorial:k) • average R (List.ofFn X) := by
  rw [← evaluate_word,evaluate_fixed,
    smul_inv_smul₀ (by exact_mod_cast Nat.factorial_ne_zero n)]

theorem polarized_at (hw : 1 < W) (g : Certified W R) (X : Fin n → Key I)
    (h : ∀ i, 1 ≤ Weight.wt W (X i)) :
    (series hw (certified g)).U (List.ofFn fun i => atom k (X i)) =
      evaluate R n (polarized k X) := by
  rw [all_letters,evaluate_word]
  apply recover hw (certified g)
  intro t ht
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
  exact h i

theorem coefficient (hw : 1 < W) (g : Certified W R) (X : Fin n → Key I)
    (h : ∀ i, 1 ≤ Weight.wt W (X i)) :
    (series hw (certified g)).U (List.ofFn fun i => atom k (X i)) =
      (n.factorial:k)⁻¹ • rowMap R n (polarized k X).val := by
  rw [polarized_at hw g X h,evaluate_fixed]

omit [Fintype I] [DecidableEq I] in
theorem polarized_perm (k : Type) [Field k] [CharZero k] (X : Fin n → Key I)
    (π : Equiv.Perm (Fin n)) :
    polarized k X = orientation k X π • polarized k (X ∘ π) := by
  apply Subtype.ext
  change Action.orbit (signed k I n) (basisWord k X) =
    orientation k X π • Action.orbit (signed k I n) (basisWord k (X ∘ π))
  rw [← Action.orbit_move _ π,act_word,map_smul]

#print axioms full_normalization
#print axioms polarized_at
#print axioms coefficient
#print axioms polarized_perm
end Power
end Sym
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
