import HigherReconstruction.OddRoofPowerFactor
import HigherReconstruction.OddRoofPowerSigns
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

/-- Cut an actual ordered tensor after its first a factors. -/
def delta (k A : Type) [Field k] (a b : ℕ) :
    Space k A (a+b) →ₗ[k] (Space k A a ⊗[k] Space k A b) :=
  extend k (fun X : Fin (a+b) → A => basisWord k (left X) ⊗ₜ[k] basisWord k (right X))

theorem delta_word (k : Type) [Field k] (X : Fin (a+b) → A) :
    delta k A a b (basisWord k X) =
    basisWord k (left X) ⊗ₜ[k] basisWord k (right X) := by
  rw [delta,extend_word]

omit [Fintype I] [DecidableEq I] in
/-- In the unnormalized invariant convention, each ordered unshuffle contributes
exactly one pair of unnormalized shorter tensors, including empty blocks. -/
theorem deconcatenate (k : Type) [Field k] [CharZero k] (X : Fin (a+b) → Key I) :
    delta k (Key I) a b (polarized k X).val =
    ∑ τ : Cuts a b, orientation k X τ.val •
      ((polarized k (left (X ∘ τ.val))).val ⊗ₜ[k] (polarized k (right (X ∘ τ.val))).val) := by
  rw [polarized_sum,map_sum,reindex]
  apply sum_congr rfl
  intro τ _
  rw [polarized_sum,polarized_sum,TensorProduct.sum_tmul,smul_sum]
  apply sum_congr rfl
  intro π _
  rw [TensorProduct.tmul_sum,smul_sum]
  apply sum_congr rfl
  intro μ _
  rw [map_smul,delta_word,orientation_mul,join_sign,TensorProduct.smul_tmul_smul,smul_smul]
  rw [show X ∘ (τ.val * join π μ) = (X ∘ τ.val) ∘ join π μ from rfl,join_left,join_right]

#print axioms delta_word
#print axioms deconcatenate
end Slice
end Power
end Sym
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
