import HigherReconstruction.OddRoofPowerOrdinary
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

/-- Bring the contiguous a-letter block starting at slot j to the front,
preserving all other letters in order. Slots are zero based. -/
def spin (a : ℕ) (j : Fin (1+b)) : Equiv.Perm (Fin (a+b)) where
  toFun i := ⟨if i.val<a then j.val+i.val else
              if i.val<a+j.val then i.val-a else i.val, by split_ifs <;> omega⟩
  invFun i := ⟨if i.val<j.val then a+i.val else
               if i.val<j.val+a then i.val-j.val else i.val, by split_ifs <;> omega⟩
  left_inv i := by
    apply Fin.ext
    dsimp only
    split_ifs <;> omega
  right_inv i := by
    apply Fin.ext
    dsimp only
    split_ifs <;> omega

theorem spin_front (a : ℕ) (j : Fin (1+b)) (i : Fin a) :
    (spin a j (Fin.castAdd b i)).val = j.val+i.val := by
  simp only [spin,Equiv.coe_fn_mk,Fin.coe_castAdd,if_pos i.isLt]

theorem spin_back (a : ℕ) (j : Fin (1+b)) (i : Fin b) :
    (spin a j (Fin.natAdd a i)).val = if i.val < j.val then i.val else a+i.val := by
  simp only [spin,Equiv.coe_fn_mk,Fin.coe_natAdd]
  split_ifs <;> omega

theorem spin_zero (j : Fin (1+b)) :
    spin 1 j (Fin.castAdd b 0) = j := by
  apply Fin.ext
  rw [spin_front]
  simp

def blockAt (a : ℕ) (j : Fin (1+b)) (X : Fin (a+b) → A) :
    Fin a → A := left (X ∘ spin a j)
def eraseAt (a : ℕ) (j : Fin (1+b)) (X : Fin (a+b) → A) :
    Fin b → A := right (X ∘ spin a j)
def replaceAt (a : ℕ) (j : Fin (1+b)) (X : Fin (a+b) → A) (t : A) :
    Fin (1+b) → A := prepend t (eraseAt a j X) ∘ (spin 1 j).symm

theorem blockAt_val (a : ℕ) (j : Fin (1+b)) (X : Fin (a+b) → A) (i : Fin a) :
    blockAt a j X i = X ⟨j.val+i.val,by omega⟩ := by
  apply congrArg X
  exact Fin.ext (spin_front a j i)

theorem eraseAt_val (a : ℕ) (j : Fin (1+b)) (X : Fin (a+b) → A) (i : Fin b) :
    eraseAt a j X i = X ⟨if i.val < j.val then i.val else a+i.val,by split <;> omega⟩ := by
  apply congrArg X
  exact Fin.ext (spin_back a j i)

theorem replaceAt_word (a : ℕ) (j : Fin (1+b)) (X : Fin (a+b) → A) (t : A) :
    replaceAt a j X t ∘ spin 1 j = prepend t (eraseAt a j X) := by
  funext i
  simp only [replaceAt,Function.comp_apply,symm_apply_apply]

#print axioms spin_front
#print axioms spin_back
#print axioms spin_zero
#print axioms blockAt_val
#print axioms eraseAt_val
#print axioms replaceAt_word
end Slice
end Power
end Sym
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
