import HigherReconstruction.OddRoofPowerPair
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

variable [CharZero k]
/-- Extend the pair operator to ordered tensors using the half-sum convention.
Its value on the full invariant pair below has no residual factor. -/
def binary (hw : 1 < W) (k : Type) [Field k] [CharZero k]
    (o : Weight.Labels I) : Space k (Key I) 2 →ₗ[k] (Key I →₀ k) :=
  (2:k)⁻¹ • extend k (fun X : Fin 2 → Key I => pairKeys hw k o (X 0) (X 1))

theorem binary_word (hw : 1 < W) (k : Type) [Field k] [CharZero k]
    (o : Weight.Labels I) (X : Fin 2 → Key I) :
    binary hw k o (polarized k X).val = pairKeys hw k o (X 0) (X 1) := by
  rw [binary,LinearMap.smul_apply,polarized₂,map_add,map_smul,extend_word,extend_word]
  simp only [Function.comp_apply,swap_apply_left,swap_apply_right]
  rw [← pairKeys_swap,← two_smul k,inv_smul_smul₀ (by norm_num)]

/-- It is the actual source Schouten value, not merely a formal label sum. -/
theorem binary_realizes (hw : 1 < W) (k : Type) [Field k] [CharZero k]
    (o : Weight.Labels I) (X : Fin 2 → Key I) :
    Finsupp.linearCombination k (fun t : Key I => Cut.keyAtom t (1:k))
      (binary hw k o (polarized k X).val) = pair o k (X 0) (X 1) := by
  rw [binary_word,pairKeys_eq,map_sum]
  simp only [map_smul,Finsupp.linearCombination_single,one_smul]
  exact (exact_expansion hw (pair_slice o k _ _)).symm

#print axioms binary_word
#print axioms binary_realizes
end Slice
end Power
end Sym
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
