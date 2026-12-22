import HigherReconstruction.OddRoofSymCross
/-! Identify the concrete two adjacent positions in an ordered
word without choosing a sorting or an order on the key type. -/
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

theorem adjacent {A : Type} (l r : List A) (a b : A) :
    ∃ n, ∃ X : Fin n → A, ∃ i j : Fin n,
      j.val=i.val+1 ∧ X i=a ∧ X j=b ∧ List.ofFn X=l++a::b::r ∧
      List.ofFn (X ∘ swap i j)=l++b::a::r := by
  let z := l++a::b::r
  let i : Fin z.length := ⟨l.length,by simp [z]⟩
  let j : Fin z.length := ⟨l.length+1,by simp [z]⟩
  have hi : z.get i = a := by
    change (l++a::b::r)[l.length] = a
    rw [List.getElem_append_right le_rfl]
    simp
  have hj : z.get j = b := by
    change (l++a::b::r)[l.length+1] = b
    rw [List.getElem_append_right (by omega)]
    simp
  refine ⟨z.length,z.get,i,j,rfl,hi,hj,List.ofFn_get _,?_⟩
  refine List.ext_getElem (by simp [z];omega) ?_
  intro t ht _
  rw [List.getElem_ofFn,Function.comp_apply]
  have h : t < z.length := by simpa using ht
  by_cases h₀ : t=l.length
  · subst t
    change z.get (swap i j i) = _
    rw [swap_apply_left,hj,List.getElem_append_right le_rfl]
    simp
  by_cases h₁ : t=l.length+1
  · subst t
    change z.get (swap i j j) = _
    rw [swap_apply_right,hi,List.getElem_append_right (by omega)]
    simp
  have en : (⟨t,h⟩ : Fin z.length) ≠ i := fun e => h₀ (congrArg Fin.val e)
  have fn : (⟨t,h⟩ : Fin z.length) ≠ j := fun e => h₁ (congrArg Fin.val e)
  rw [swap_apply_of_ne_of_ne en fn]
  change (l++a::b::r)[t] = _
  by_cases q : t < l.length
  · rw [List.getElem_append_left q,List.getElem_append_left q]
  rw [List.getElem_append_right (le_of_not_gt q),List.getElem_append_right (le_of_not_gt q)]
  simp only [List.getElem_cons,dif_neg (show t-l.length ≠ 0 by omega),
    dif_neg (show t-l.length-1 ≠ 0 by omega)]

#print axioms adjacent
end Sym
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
