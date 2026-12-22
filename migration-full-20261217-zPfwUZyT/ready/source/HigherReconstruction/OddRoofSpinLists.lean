import HigherReconstruction.OddRoofSpinRead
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

namespace Bar

def grade (x : Key I) : ℤ := deg x-1

omit [Fintype I] [DecidableEq I] in
theorem lead_take (X : Fin (2+b) → Key I) (j : Fin (1+b)) :
    degree grade ((List.ofFn X).take j.val) = lead j X := by
  rw [degree,List.map_take,List.map_ofFn,List.sum_take_ofFn,lead,← sum_filter]
  symm
  refine sum_bij (fun i _ => (⟨i.val,by omega⟩ : Fin (2+b))) ?_ ?_ ?_ ?_
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
  · intro i _ l _ e
    exact Fin.ext (congrArg (@Fin.val (2+b)) e)
  · intro i hi
    have e := (mem_filter.mp hi).2
    exact ⟨⟨i.val,by omega⟩,mem_filter.mpr ⟨mem_univ _,e⟩,rfl⟩
  intro i _
  rfl

theorem replaced (j : Fin (1+b)) (X : Fin (2+b) → A) (t : A) :
    List.ofFn (replaceAt 2 j X t) =
      (List.ofFn X).take j.val ++ [t] ++ (List.ofFn X).drop (j.val+2) := by
  have e : ((List.ofFn X).take j.val).length = j.val := by
    rw [List.length_take,List.length_ofFn,min_eq_left (by omega)]
  rw [List.append_assoc,List.singleton_append]
  refine List.ext_getElem ?_ ?_
  · rw [List.length_append,List.length_cons,List.length_drop,List.length_ofFn,e,List.length_ofFn]
    omega
  intro i hi _
  rw [List.getElem_ofFn]
  have h : i < 1+b := by rw [List.length_ofFn] at hi; exact hi
  rcases lt_trichotomy i j.val with hl|hl|hl
  · rw [replaceAt_before j X t ⟨i,h⟩ hl,List.getElem_append_left (by omega),
        List.getElem_take,List.getElem_ofFn]
  · subst i
    rw [List.getElem_append_right (by omega)]
    simp only [e,Nat.sub_self,List.getElem_cons_zero]
    exact replaceAt_here 2 j X t
  rw [List.getElem_append_right (by omega),replaceAt_after j X t ⟨i,h⟩ hl]
  have hm : i-j.val = (i-(j.val+1))+1 := by omega
  simp only [e,hm,List.getElem_cons_succ,List.getElem_drop,List.getElem_ofFn]
  apply congrArg X
  apply Fin.ext
  dsimp only
  omega

#print axioms lead_take
#print axioms replaced
end Bar
end Slice
end Power
end Sym
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
