import HigherReconstruction.ContactBarColorFiber
import HigherReconstruction.ContactNormalizedBarFaces

/-! The comparison shuffle is attached to a multiset of actual graded
basis labels rather than to an arbitrary order on its occurrences. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.BarAdjacent
open Finset

variable {J C : Type} [Fintype J] [DecidableEq C]

theorem countColor_fiber (word : J → C) (c : C) [Fintype (Fiber word c)] :
    countColor word c = Fintype.card (Fiber word c) :=
  (Fintype.card_of_subtype (univ.filter fun j => word j = c)
    (fun _ => by simp only [mem_filter,mem_univ,true_and])).symm

theorem countColor_rename (word : J → C) (e : Equiv.Perm J) :
    countColor (word ∘ e) = countColor word := by
  classical
  funext c
  rw [countColor_fiber,countColor_fiber]
  apply Fintype.card_congr
  exact {
    toFun := fun x => ⟨e x.1, x.2⟩
    invFun := fun x => ⟨e.symm x.1, by simpa only [Function.comp_apply,Equiv.apply_symm_apply] using x.2⟩
    left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
    right_inv := fun x => Subtype.ext (e.apply_symm_apply x.1)
  }

#print axioms countColor_rename
end HigherReconstruction.ContactFormal.BarAdjacent

namespace HigherReconstruction.ContactFormal.NormalizedBar
open Finset HigherReconstruction.ContactFormal.BarAdjacent
variable {k A C : Type} [Field k] [Ring A] [Algebra k A] [Fintype C] [DecidableEq C]

theorem divided_rename {n : ℕ} (word : Fin n → C) (v : C → A) (e : Equiv.Perm (Fin n)) :
    divided (k:=k) (word ∘ e) v = divided word v := by
  rw [divided,divided,countColor_rename]
  congr 1
  exact permuteWords_rename word (fun w => letterTensor (k:=k) (v ∘ w)) e

omit [Fintype C] in
theorem count_delete {n : ℕ} (word : Fin (n+1) → C) (p : Fin (n+1)) :
    countColor (deleteFirst word p) =
      Function.update (countColor word) (word p) (countColor word (word p)-1) := by
  classical
  funext c
  let a : Fin (n+1) → C := word ∘ Equiv.swap 0 p
  have ha := congrFun (countColor_rename word (Equiv.swap 0 p)) c
  have sum_count {m : ℕ} (f : Fin m → C) :
      countColor f c = ∑ i : Fin m, if f i = c then (1:ℕ) else 0 := by
    rw [countColor,← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
  have h : countColor word c =
      (if word p = c then 1 else 0) + countColor (deleteFirst word p) c := by
    calc
      countColor word c = countColor a c := ha.symm
      _ = _ := by rw [sum_count,Fin.sum_univ_succ,sum_count]; simp [a,deleteFirst]
  by_cases hc : c = word p
  · rw [hc,Function.update_self]
    have hp : countColor word (word p) = 1 + countColor (deleteFirst word p) (word p) := by
      simpa only [hc,if_pos rfl] using h
    omega
  · rw [Function.update_of_ne hc]
    have no : word p ≠ c := Ne.symm hc
    simpa only [if_neg no,zero_add] using h.symm

theorem weighted_left_delete {n : ℕ} (word : Fin (n+1) → C) (v : C → A)
    (p : Fin (n+1)) :
      weightedRest (k:=k) word (leftFace (k:=k) v) (word p) =
        outer (v (word p)) (divided (deleteFirst word p) v) 1 := by
  have hp : 0 < countColor word (word p) := Finset.card_pos.mpr
    ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  rw [weightedRest,if_pos hp,restShuffle_spec,← count_delete]
  change (divisor (k:=k) (countColor (deleteFirst word p)))⁻¹ •
    (∑ σ : Equiv.Perm (Fin n), outerSlot (v (word p)) 1
      (letterTensor (v ∘ deleteFirst word p ∘ σ))) = _
  rw [← map_sum,← map_smul,divided,outerSlot_apply]

theorem weighted_right_delete {n : ℕ} (word : Fin (n+1) → C) (v : C → A)
    (p : Fin (n+1)) :
      weightedRest (k:=k) word (rightFace (k:=k) v) (word p) =
        outer 1 (divided (deleteFirst word p) v) (v (word p)) := by
  have hp : 0 < countColor word (word p) := Finset.card_pos.mpr
    ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  rw [weightedRest,if_pos hp,restShuffle_spec,← count_delete]
  change (divisor (k:=k) (countColor (deleteFirst word p)))⁻¹ •
    (∑ σ : Equiv.Perm (Fin n), outerSlot 1 (v (word p))
      (letterTensor (v ∘ deleteFirst word p ∘ σ))) = _
  rw [← map_sum,← map_smul,divided,outerSlot_apply]

#print axioms divided_rename
#print axioms count_delete
#print axioms weighted_left_delete
#print axioms weighted_right_delete
end HigherReconstruction.ContactFormal.NormalizedBar
