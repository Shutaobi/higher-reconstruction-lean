import HigherReconstruction.OddRoofSpinSign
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

theorem replaceAt_here (a : ℕ) (j : Fin (1+b)) (X : Fin (a+b) → A) (t : A) :
    replaceAt a j X t j = t := by
  have e := congrFun (replaceAt_word a j X t) (Fin.castAdd b 0)
  rw [Function.comp_apply,spin_zero,prepend,Fin.append_left] at e
  exact e

theorem replaceAt_else (a : ℕ) (j : Fin (1+b)) (X : Fin (a+b) → A) (t : A)
    (l : Fin (1+b)) (h : l ≠ j) :
    replaceAt a j X t l =
      X ⟨if l.val<j.val then l.val else a+(l.val-1),by split <;> omega⟩ := by
  let u : Fin b := ⟨if l.val<j.val then l.val else l.val-1,by split <;> omega⟩
  have hu : spin 1 j (Fin.natAdd 1 u) = l := by
    apply Fin.ext
    rw [spin_back]
    dsimp only [u]
    split_ifs <;> omega
  have e := congrFun (replaceAt_word a j X t) (Fin.natAdd 1 u)
  rw [Function.comp_apply,hu,prepend,Fin.append_right,eraseAt_val] at e
  rw [e]
  apply congrArg X
  apply Fin.ext
  dsimp only [u]
  split_ifs <;> omega

theorem replaceAt_before (j : Fin (1+b)) (X : Fin (2+b) → A) (t : A)
    (l : Fin (1+b)) (h : l < j) :
    replaceAt 2 j X t l = X ⟨l.val,by omega⟩ := by
  rw [replaceAt_else 2 j X t l h.ne]
  simp only [show l.val<j.val from h,↓reduceIte]

theorem replaceAt_after (j : Fin (1+b)) (X : Fin (2+b) → A) (t : A)
    (l : Fin (1+b)) (h : j < l) :
    replaceAt 2 j X t l = X ⟨l.val+1,by omega⟩ := by
  rw [replaceAt_else 2 j X t l h.ne']
  apply congrArg X
  apply Fin.ext
  dsimp only
  split <;> omega

theorem neighboring (j : Fin (1+b)) (X : Fin (2+b) → A) :
    blockAt 2 j X 0 = X ⟨j.val,by omega⟩ ∧ blockAt 2 j X 1 = X ⟨j.val+1,by omega⟩ :=
  ⟨blockAt_val 2 j X 0,blockAt_val 2 j X 1⟩

#print axioms replaceAt_here
#print axioms replaceAt_else
#print axioms replaceAt_before
#print axioms replaceAt_after
#print axioms neighboring
end Slice
end Power
end Sym
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
