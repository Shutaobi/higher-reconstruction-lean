import HigherReconstruction.DiagonalBRTVSYStalkGenericRaw

/-!
# The two-merge cosimplicial relation on the literal represented tuple

This is an equality of the actual recursive merges, with the exact
shift of the second index. Overlapping merges are compared by
associativity; disjoint merges preserve the same ordered tail.
-/

universe u
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.GenericRaw

variable {R : Type u} [CommRing R]

private theorem merge_head (n : ℕ) (w : Fin (n + 2) → R) :
    merge (n + 1) 0 w =
      Fin.cons (w 0 * (Fin.tail w) 0) (Fin.tail (Fin.tail w)) := rfl

private theorem merge_tail (n : ℕ) (i : Fin n) (w : Fin (n + 2) → R) :
    merge (n + 1) i.succ w = Fin.cons (w 0) (merge n i (Fin.tail w)) := rfl

theorem merge_merge (n : ℕ) (i : Fin n) (j : Fin (n + 1)) (h : j.val ≤ i.val)
    (w : Fin (n + 2) → R) :
    merge n i (merge (n + 1) j w) =
      merge n (j.castLT (lt_of_le_of_lt h i.isLt)) (merge (n + 1) i.succ w) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
      cases j using Fin.cases with
      | zero =>
          have hj : (0 : Fin (n + 2)).castLT (lt_of_le_of_lt h i.isLt) = (0 : Fin (n + 1)) := rfl
          rw [hj]
          cases i using Fin.cases with
          | zero =>
              simp only [merge_head, merge_tail, Fin.cons_zero, Fin.tail_cons]
              rw [mul_assoc]
          | succ i =>
              simp only [merge_head, merge_tail, Fin.cons_zero, Fin.tail_cons]
      | succ j =>
          cases i using Fin.cases with
          | zero => exact (Nat.not_succ_le_zero _ h).elim
          | succ i =>
              have h' : j.val ≤ i.val := Nat.le_of_succ_le_succ h
              have hj : j.succ.castLT (lt_of_le_of_lt h i.succ.isLt) =
                  (j.castLT (lt_of_le_of_lt h' i.isLt)).succ := rfl
              rw [hj]
              simp only [merge_tail, Fin.cons_zero, Fin.tail_cons]
              rw [ih i j h' (Fin.tail w), merge_tail]

#print axioms merge_merge

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.GenericRaw
