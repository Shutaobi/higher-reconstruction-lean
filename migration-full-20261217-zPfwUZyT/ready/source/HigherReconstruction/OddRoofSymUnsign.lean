import HigherReconstruction.OddRoofSymPriority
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


theorem tick_reindex (s : Finset (Fin n)) (d : Fin n → ℤ) (i j : Fin n) :
    tick d (unshuffle s) ((unshuffle s).symm i) ((unshuffle s).symm j) =
      if i ∈ s ∧ j ∈ sᶜ ∧ j < i then d i * d j else 0 := by
  rw [tick,apply_symm_apply,apply_symm_apply,if_congr (reversed s i j) rfl rfl]

theorem inversion_split (d : Fin n → ℤ) (s : Finset (Fin n)) :
    inversions d (unshuffle s) =
      ∑ i ∈ s, ∑ j ∈ sᶜ, if j < i then d i * d j else 0 := by
  rw [inversions,← Equiv.sum_comp (unshuffle s).symm
    (fun i => ∑ j, tick d (unshuffle s) i j)]
  trans ∑ i, ∑ j, if i ∈ s ∧ j ∈ sᶜ ∧ j < i then d i * d j else 0
  · apply sum_congr rfl
    intro i _
    rw [← Equiv.sum_comp (unshuffle s).symm
      (fun j => tick d (unshuffle s) ((unshuffle s).symm i) j)]
    simp only [tick_reindex]
  have a : ∀ i ∉ s,
      (∑ j, if i ∈ s ∧ j ∈ sᶜ ∧ j < i then d i * d j else 0) = 0 :=
    fun _ hi => by simp [hi]
  rw [← sum_subset (subset_univ s) (fun i _ hi => a i hi)]
  apply sum_congr rfl
  intro i hi
  have b : ∀ j ∉ sᶜ, (if i ∈ s ∧ j ∈ sᶜ ∧ j < i then d i * d j else 0) = 0 :=
    fun j hj => if_neg (fun h => hj h.2.1)
  rw [← sum_subset (subset_univ sᶜ) (fun j _ hj => b j hj)]
  apply sum_congr rfl
  intro j hj
  rw [if_congr (show
    (i ∈ s ∧ j ∈ sᶜ ∧ j < i) ↔ j < i from ⟨fun h => h.2.2,fun h => ⟨hi,hj,h⟩⟩) rfl rfl]

omit [Fintype I] [DecidableEq I] in
theorem letter_sign (x : Fin n → Letter k I) (s : Finset (Fin n)) :
    koszul x s = Weight.χ k (inversions (fun i => shift (x i)) (unshuffle s)) := by
  rw [koszul,inversion_split]

omit [Fintype I] [DecidableEq I] in
theorem unshuffle_sign (k : Type) [Field k] (X : Fin n → Key I) (s : Finset (Fin n)) :
    koszul (fun i => atom k (X i)) s = orientation k X (unshuffle s) := by
  rw [orientation,inversion_split]
  rfl

omit [Fintype I] [DecidableEq I] in
theorem signed_pairs (k : Type) [Field k] (X : Fin n → Key I) (s : Finset (Fin n)) :
    koszul (fun i => atom k (X i)) s = (-1:k)^(oddPairs X (unshuffle s)).card := by
  rw [unshuffle_sign,orientation_koszul]

#print axioms tick_reindex
#print axioms inversion_split
#print axioms letter_sign
#print axioms unshuffle_sign
#print axioms signed_pairs
end Sym
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
