import HigherReconstruction.DiagonalNormalPrefix
/-! Graded normalized bar resolution of the ordinary diagonal.
All outer tensors are unrotated; k-linear maps are not required to be continuous. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open scoped TensorProduct
open Finset HigherReconstruction.ContactFormal.OddLaurent
    HigherReconstruction.ContactFormal.BarAdjacent
variable {k A : Type} [Field k] [Ring A] [Algebra k A] {n : ℕ}
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 125000

namespace Pieces
variable (P : Pieces k A)

theorem pure (e : Fin (n+1) → ℤ) (v : Fin (n+1) → A) (h : ∀ i, v i ∈ P.G (e i)) :
    delta P.sign n (term 1 v 1) = faces e v := by
  induction n with
  | zero =>
    rw [term_insert 1 1 v,bottom,map_one,one_mul,mul_one,faces,Finset.univ_eq_empty,Finset.sum_empty,
      zero_add (start (k:=k) v - finish e v),start,finish,show width (lead e) = 0 by simp [width],
      show parity k 0 = 1 by simp [parity],one_smul,
      show lead v = empty A from Subsingleton.elim _ _]
    rfl
  | succ n ih =>
    rw [faces_next,term_insert 1 1 v,d_next,map_one,left_one]
    have R : term (k:=k) (v 0) (rest v) 1 = left (n+1) (v 0) (term 1 (rest v) 1) := by
      rw [left_term,mul_one]
    have neg : parity k (e 0-1) = -parity k (e 0) := by
      rw [sub_eq_add_neg,parity_add]
      simp [parity]
    rw [R,signed_left P (h 0),ih (rest e) (rest v) (fun i => h i.succ),map_smul,neg,
      neg_smul (parity k (e 0)) (drag n (v 0) (faces (rest e) (rest v))),← sub_eq_add_neg,left_term,mul_one]
    rfl

theorem on_term (e : Fin (n+1) → ℤ) (v : Fin (n+1) → A) (h : ∀ i, v i ∈ P.G (e i))
    {r : ℤ} {a : A} (ha : a ∈ P.G r) (b : A) :
    delta P.sign n (term a v b) = parity k r • left n a (right n b (faces e v)) := by
  rw [← P.pure e v h,← d_right,right_term,one_mul,← P.signed_left ha,left_term,mul_one]

#print axioms pure
#print axioms on_term
end Pieces
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
