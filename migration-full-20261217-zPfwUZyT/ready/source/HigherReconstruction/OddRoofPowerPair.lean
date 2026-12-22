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

theorem perms₂ : (univ : Finset (Equiv.Perm (Fin 2))) = {1,swap 0 1} := by
  have ne : (1 : Equiv.Perm (Fin 2)) ≠ swap 0 1 := by
    intro e
    have h := DFunLike.congr_fun e 0
    simp at h
  symm
  apply eq_of_subset_of_card_le (subset_univ _)
  rw [card_univ,Fintype.card_perm,Fintype.card_fin,card_insert_of_notMem (by simpa),
    card_singleton]
  decide

omit [Fintype I] [DecidableEq I] in
theorem sign₂ (k : Type) [Field k] (X : Fin 2 → Key I) :
    orientation k X (swap 0 1) = Weight.χ k ((deg (X 0)-1)*(deg (X 1)-1)) := by
  rw [orient_swap k X (swap 0 1) 0 1 rfl,swap_mul_self,orient_id,mul_one]

omit [Fintype I] [DecidableEq I] in
theorem polarized₂ (k : Type) [Field k] [CharZero k] (X : Fin 2 → Key I) :
    (polarized k X).val = basisWord k X +
      Weight.χ k ((deg (X 0)-1)*(deg (X 1)-1)) • basisWord k (X ∘ swap 0 1) := by
  have ne : (1 : Equiv.Perm (Fin 2)) ≠ swap 0 1 := by
    intro e
    have h := DFunLike.congr_fun e 0
    simp at h
  rw [polarized_sum,perms₂,sum_insert (by simpa),sum_singleton,sign₂,orient_id,one_smul]
  rfl

variable [CharZero k]
/-- The Q₂ coefficient is taken from the full unnormalized invariant pair,
then read in its exact finite bidegree. -/
def pairKeys (hw : 1 < W) (k : Type) [Field k] [CharZero k]
    (o : Weight.Labels I) (i j : Key I) : Key I →₀ k :=
  ∑ t ∈ lane I hw (deg i+deg j) (Weight.wt W i+Weight.wt W j),
    Weight.entry t (Norm.Q₂ (Norm.poly k o) (Norm.poly_symmetric k o)
      (Norm.invariant (deg i) (deg j) (Cut.keyAtom i (1:k)) (Cut.keyAtom j (1:k)))) •
      Finsupp.single t (1:k)

theorem pairKeys_eq (hw : 1 < W) (k : Type) [Field k] [CharZero k]
    (o : Weight.Labels I) (i j : Key I) :
    pairKeys hw k o i j =
    ∑ t ∈ lane I hw (deg i+deg j) (Weight.wt W i+Weight.wt W j),
      Weight.entry t (pair o k i j) • Finsupp.single t (1:k) := by
  rw [pairKeys,Norm.Q₂_on_pair]
  rfl

theorem pairKeys_swap (hw : 1 < W) (k : Type) [Field k] [CharZero k]
    (o : Weight.Labels I) (i j : Key I) :
    pairKeys hw k o i j =
    Weight.χ k ((deg i-1)*(deg j-1)) • pairKeys hw k o j i := by
  rw [pairKeys_eq,pairKeys_eq,add_comm (deg j),add_comm (Weight.wt W j),smul_sum]
  apply sum_congr rfl
  intro t _
  have h : pair o k i j = Weight.χ k ((deg i-1)*(deg j-1)) • pair o k j i :=
    Norm.poly_symmetric k o (deg i) (deg j) (Cut.keyAtom i (1:k)) (Cut.keyAtom j (1:k))
  rw [h,map_smul,smul_eq_mul,mul_smul]

#print axioms perms₂
#print axioms sign₂
#print axioms polarized₂
#print axioms pairKeys_eq
#print axioms pairKeys_swap
end Slice
end Power
end Sym
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
