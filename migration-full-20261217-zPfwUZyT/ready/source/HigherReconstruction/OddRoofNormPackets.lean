import HigherReconstruction.OddRoofNormBracket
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
variable {V A : Type} [AddCommGroup V] [Module k V] [AddCommGroup A] [Module k A]


def level (d : Fin n → ℤ) (s : Finset (Fin n)) : ℤ := (∑ i ∈ s, d i)+1

theorem reversed_weight (d : Fin n → ℤ) (s : Finset (Fin n)) :
    inversions d (unshuffle s) + inversions d (unshuffle sᶜ) =
      (level d s - 1) * (level d sᶜ - 1) := by
  rw [inversion_split,inversion_split,compl_compl,level,level,add_sub_cancel_right,
    add_sub_cancel_right,sum_comm (s:=sᶜ),← sum_add_distrib,sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro j hj
  have ne : i ≠ j := ne_of_mem_of_not_mem hi (mem_compl.mp hj)
  rcases lt_or_gt_of_ne ne with e|e
  · rw [if_neg e.not_gt,if_pos e,zero_add,mul_comm]
  rw [if_pos e,if_neg e.not_gt,add_zero]

def packet (k : Type) [Field k] [Module k V] (d : Fin n → ℤ)
    (F : Finset (Fin n) → V) (s : Finset (Fin n)) : Two k V :=
  Weight.χ k (inversions d (unshuffle s)) •
    pure k (level d s) (level d sᶜ) (F s) (F sᶜ)

theorem packet_flip (k : Type) [Field k] [Module k V] (d : Fin n → ℤ)
    (F : Finset (Fin n) → V) (s : Finset (Fin n)) :
    twist k V (packet k d F s) = packet k d F sᶜ := by
  rw [packet,map_smul,flip_pure,smul_smul,← reversed_weight,
    Weight.sign_sum,← mul_assoc,Weight.sign_square,one_mul,packet,compl_compl]

def allSplits (k : Type) [Field k] [Module k V] (d : Fin n → ℤ)
    (F : Finset (Fin n) → V) : fixedSpace (twist k V) :=
  ⟨∑ s, packet k d F s,by
    rw [fixed_iff,map_sum]
    let c : Equiv.Perm (Finset (Fin n)) := ⟨compl,compl,compl_compl,compl_compl⟩
    exact Fintype.sum_equiv c _ _ (packet_flip k d F)⟩

theorem Q₂_all [CharZero k] (B : Binary k V A) (h : Symmetry B)
    (d : Fin n → ℤ) (F : Finset (Fin n) → V) :
    Q₂ B h (allSplits k d F) = (2:k)⁻¹ •
      ∑ s, Weight.χ k (inversions d (unshuffle s)) •
        B (level d s) (level d sᶜ) (F s) (F sᶜ) := by
  rw [Q₂_on_invariant]
  simp only [allSplits,packet,map_sum,map_smul,apply_pure]

#print axioms reversed_weight
#print axioms packet_flip
#print axioms allSplits
#print axioms Q₂_all
end Norm
end Sym
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
