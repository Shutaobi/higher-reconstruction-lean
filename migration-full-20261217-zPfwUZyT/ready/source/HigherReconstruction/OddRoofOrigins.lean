import HigherReconstruction.OddRoofPaths

/-! The prism is an explicit finite sum on each word. Every coefficient
is controlled by words obtained by replacing a prefix by an even word
and inserting q raised to its last state. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I] [CharZero k]
set_option maxHeartbeats 800000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
variable (P : Palette k I)

variable {T : Type*}

theorem even_labels (i : Bool) (w : List (T × ℤ)) :
    ∃ l : List (T × ℤ), labels i w = l.map Taylor.twice := by
  induction w generalizing i with
  | nil => exact ⟨[],rfl⟩
  | cons a w ih =>
    obtain ⟨m,hm⟩ := move_even i a
    obtain ⟨l,hl⟩ := ih (first i a)
    refine ⟨(a.1,m)::l,?_⟩
    rw [labels,List.map_cons,hl]
    exact congrArg (· :: l.map Taylor.twice) (Prod.ext rfl hm)

theorem even_fixed (i : Bool) (w : List (T × ℤ)) :
    labels i (w.map Taylor.twice) = w.map Taylor.twice ∧ lastState i (w.map Taylor.twice) = i := by
  induction w generalizing i with
  | nil => exact ⟨rfl,rfl⟩
  | cons a w ih =>
    have e : first i (Taylor.twice a) = i := turn_even i a.2
    rw [List.map_cons,labels,lastState,e,move_twice,(ih i).1,(ih i).2]
    exact ⟨rfl,rfl⟩

theorem length_labels (i : Bool) (w : List (T × ℤ)) : (labels i w).length = w.length := by
  induction w generalizing i with
  | nil => rfl
  | cons a w ih => rw [labels,List.length_cons,List.length_cons,ih]

theorem labels_unit (i : Bool) (w : List (T × ℤ)) {u : T} (h : (u,0) ∈ w) :
    (u,0) ∈ labels i w := by
  induction w generalizing i with
  | nil => simp at h
  | cons a w ih =>
    rw [labels]
    rcases List.mem_cons.mp h with h|h
    · subst a
      have e : moveLabel i (u,0) = (u,0) := by
        simp [moveLabel,adjusted,first,turn]
      rw [e]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih _ h)

def marked (i : Bool) (l r : List (E P)) :=
  labels i l ++ (P.u,bit (lastState i l))::r

def coefficient : Bool → List (E P) → k
  | _,[] => 1
  | i,a::w => sy P i (first i a) a * coefficient (first i a) w

theorem framed_eq (i : Bool) (w : List (E P)) :
    framed P i w = coefficient P i w • word (labels i w) := by
  induction w generalizing i with
  | nil => rw [framed,coefficient,labels,word_nil,one_smul]
  | cons a w ih =>
    rw [framed,Y_atom,map_smul,ih,smul_mul_assoc,mul_smul_comm,coefficient,mul_smul,
      labels,basis_cons]
    rfl

theorem U_splits (i : Bool) (w : List (E P)) :
    U P i (word w) = ((splits w).map fun lr =>
      framed P i lr.1 * letter (q P (lastState i lr.1)) * word lr.2).sum := by
  induction w generalizing i with
  | nil => simp [splits,word_nil,U_one,framed,lastState]
  | cons a w ih =>
    rw [U_cons,ih,splits,List.map_cons,List.sum_cons,List.map_map]
    simp only [framed,lastState,one_mul,Function.comp_def]
    let m := LinearMap.mul k (W P) (letter (Y P i (first i a) (atom P a)))
    apply congrArg (letter (q P i) * word (a::w) + ·)
    change m _ = _
    rw [map_list_sum,List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    rintro ⟨l,r⟩ _
    simp only [m,Function.comp_apply,LinearMap.mul_apply',mul_assoc]

theorem U_terms (i : Bool) (w : List (E P)) :
    U P i (word w) = ((splits w).map fun lr =>
      coefficient P i lr.1 • word (marked P i lr.1 lr.2)).sum := by
  rw [U_splits]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨l,r⟩ _
  rw [framed_eq,smul_mul_assoc,smul_mul_assoc,marked,word_append,basis_cons,mul_assoc]

theorem U_origin {f : Taylor.Co k (E P)} {i : Bool} {w : List (E P)} {a : E P}
    (h : a ∈ (Twist.eps f (U P i (word w))).support) :
    ∃ l r, l ++ r = w ∧ a ∈ (f (marked P i l r)).support := by
  by_contra hn
  apply Finsupp.mem_support_iff.mp h
  change (Finsupp.lapply a : A P →ₗ[k] k) (Twist.eps f (U P i (word w))) = 0
  rw [U_terms,map_list_sum,map_list_sum,List.map_map,List.map_map]
  apply List.sum_eq_zero
  intro b hb
  obtain ⟨⟨l,r⟩,hl,rfl⟩ := List.mem_map.mp hb
  have e : f (marked P i l r) a = 0 := by
    by_contra hv
    exact hn ⟨l,r,mem_splits.mp hl,Finsupp.mem_support_iff.mpr hv⟩
  simp only [Function.comp_apply,map_smul,Twist.eps_word,Finsupp.lapply_apply,e,smul_zero]

#print axioms even_labels
#print axioms even_fixed
#print axioms U_splits
#print axioms U_terms
#print axioms U_origin
end Prism
end Taylor
end HigherReconstruction.OddRoof
