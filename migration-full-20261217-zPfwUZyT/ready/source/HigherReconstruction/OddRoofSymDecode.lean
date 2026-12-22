import HigherReconstruction.OddRoofSymPositions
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


theorem unpack {A : Type} (X : Fin n → A) (u v : Fin n) (h : v.val=u.val+1) :
    List.ofFn X =
      (List.ofFn X).take u.val ++ X u :: X v :: (List.ofFn X).drop (v.val+1) := by
  have e := List.take_append_drop u.val (List.ofFn X)
  rw [List.drop_eq_getElem_cons (show u.val < (List.ofFn X).length by simp),← h,
    List.drop_eq_getElem_cons (show v.val < (List.ofFn X).length by simp),
    List.getElem_ofFn,List.getElem_ofFn] at e
  exact e.symm

theorem decode {A : Type} (X : Fin n → A) (u v : Fin n) (h : v.val=u.val+1) :
    ∃ l r : List A, List.ofFn X = l ++ X u :: X v :: r ∧
      List.ofFn (X ∘ swap u v) = l ++ X v :: X u :: r := by
  refine ⟨_,_,unpack X u v h,?_⟩
  rw [unpack (X ∘ swap u v) u v h,Function.comp_apply,Function.comp_apply,
    swap_apply_left,swap_apply_right]
  apply congrArg₂ (· ++ ·)
  · refine List.ext_getElem (by simp) ?_
    intro i hi _
    simp only [List.length_take,List.length_ofFn] at hi
    rw [List.getElem_take,List.getElem_take,List.getElem_ofFn,List.getElem_ofFn,
      Function.comp_apply,swap_apply_of_ne_of_ne
      (by intro e; have := congrArg Fin.val e; dsimp only at this; omega)
      (by intro e; have := congrArg Fin.val e; dsimp only at this; omega)]
  apply congrArg (X v :: ·)
  apply congrArg (X u :: ·)
  refine List.ext_getElem (by simp) ?_
  intro i _ _
  rw [List.getElem_drop,List.getElem_drop,List.getElem_ofFn,List.getElem_ofFn,
    Function.comp_apply,swap_apply_of_ne_of_ne
      (by intro e; have := congrArg Fin.val e; dsimp only at this; omega)
      (by intro e; have := congrArg Fin.val e; dsimp only at this; omega)]

#print axioms unpack
#print axioms decode
end Sym
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
