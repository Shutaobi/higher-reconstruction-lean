import HigherReconstruction.DiagonalBRTVBoundedQuotientConcatMergeOuter31
import HigherReconstruction.DiagonalBRTVBoundedQuotientConcatMergeJunction31
import HigherReconstruction.DiagonalBRTVBoundedQuotientConcatMergeInnerJunction31
import HigherReconstruction.DiagonalBRTVBoundedQuotientConcatMergeInnerSucc31

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open scoped TensorProduct DirectSum
open BoundedCoh
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B C : BoundedCoh R}

theorem concatMergeLeibniz31_zero (n : ℕ) (p q : ℤ) :
    ConcatMergeLeibniz31 k K A B C n 0 p q := by
  intro y x
  change mergeN k K A (n+1) C (p+q) (concatBlock31 k K A B 1 C (n+1) p q y x) =
    concatBlockTransport31 k K (A:=A) (B:=C) (rfl : n+1=n+1) (concatMergeLeftDegree31 p q)
      (concatBlock31 k K A B 0 C (n+1) p (q+1) (mergeN k K B 0 C q y) x) +
    degreeSign k q • concatBlockTransport31 k K (A:=A) (B:=C) (rfl : n+1=n+1) (concatMergeRightDegree31 p q)
      (concatBlock31 k K A B 1 C n (p+1) q y (mergeN k K A n B p x))
  rw [mergeN_succ k K (A:=A) (B:=C) n (p+q)]
  simp only [LinearMap.add_apply]
  rw [concatOuterJunction31 k K n p q y x, concatInnerJunction31 k K n p q y x]

theorem concatMergeLeibniz31_succ (n m : ℕ) (p q : ℤ)
    (hRec : ∀ (X : BoundedCoh R) (r : ℤ), ConcatMergeLeibniz31 k K A B X n m p r) :
    ConcatMergeLeibniz31 k K A B C n (m+1) p q := by
  intro y x
  change mergeN k K A (((n+1)+m)+1) C (p+q) (concatBlock31 k K A B (m+2) C (n+1) p q y x) =
    concatBlockTransport31 k K (A:=A) (B:=C) (rfl : ((n+1)+m)+1=((n+1)+m)+1) (concatMergeLeftDegree31 p q)
      (concatBlock31 k K A B (m+1) C (n+1) p (q+1) (mergeN k K B (m+1) C q y) x) +
    degreeSign k q • concatBlockTransport31 k K (A:=A) (B:=C)
      (congrArg Nat.succ (concatMergeLength31 n m)) (concatMergeRightDegree31 p q)
        (concatBlock31 k K A B (m+2) C n (p+1) q y (mergeN k K A n B p x))
  rw [mergeN_succ k K (A:=A) (B:=C) ((n+1)+m) (p+q), mergeN_succ k K (A:=B) (B:=C) m q]
  simp only [LinearMap.add_apply, map_add]
  rw [concatOuterMerge31 k K (n+1) m p q y x, concatInnerMerge31_succ k K n m p q hRec y x]
  exact (add_assoc _ _ _).symm

theorem concatMergeLeibniz31 (n m : ℕ) (p q : ℤ) :
    ConcatMergeLeibniz31 k K A B C n m p q := by
  have aux : ∀ (j : ℕ) (X : BoundedCoh R) (r : ℤ), ConcatMergeLeibniz31 k K A B X n j p r := by
    intro j
    induction j with
    | zero =>
      intro X r
      exact concatMergeLeibniz31_zero k K (C:=X) n p r
    | succ j ih =>
      intro X r
      exact concatMergeLeibniz31_succ k K (C:=X) n j p r ih
  exact aux m C q

#print axioms concatMergeLeibniz31_zero
#print axioms concatMergeLeibniz31_succ
#print axioms concatMergeLeibniz31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
