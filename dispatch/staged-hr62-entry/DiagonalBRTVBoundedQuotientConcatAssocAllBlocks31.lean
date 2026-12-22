import HigherReconstruction.DiagonalBRTVBoundedQuotientConcatAssocOuterZero31
import HigherReconstruction.DiagonalBRTVBoundedQuotientConcatAssocPostBlock31
import HigherReconstruction.DiagonalBRTVBoundedQuotientConcatAssocSucc31

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open scoped TensorProduct DirectSum
open BoundedCoh
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B C D : BoundedCoh R}

private theorem concatBlockTransport31_refl_length (n : ℕ) {p q : ℤ} (e : p = q) :
    concatBlockTransport31 k K (A:=A) (B:=B) (rfl : n=n) e =
      concatAssocDegree31 k K (A:=A) (B:=B) n e := by
  cases e
  rfl

theorem concatAssocOnBlocks31_zero (p q t : ℤ) (n m : ℕ) :
    ConcatAssocOnBlocks31 k K A B C D p q t n m 0 := by
  intro z y x
  cases z with
  | up g =>
    change concatBlock31 k K A B m D n p (q+t)
        (concatBlock31 k K B C 0 D m q t (ULift.up g) y) x =
      concatBlockTransport31 k K (A:=A) (B:=D) (rfl : n+m=n+m) (add_assoc p q t)
        (concatBlock31 k K A C 0 D (n+m) (p+q) t (ULift.up g)
          (concatBlock31 k K A B m C n p q y x))
    rw [concatBlock31_zero k K (A:=B) (B:=C) (C:=D) q t m g y]
    rw [concatBlock31_zero k K (A:=A) (B:=C) (C:=D) (p+q) t (n+m) g]
    cases m with
    | zero =>
      cases y with
      | up h =>
        rw [postBlock31_zero_pure k K (A:=B) g q h]
        rw [concatBlock31_zero k K (A:=A) (B:=B) (C:=D) p (q+t) n (compose g h) x]
        rw [concatBlock31_zero k K (A:=A) (B:=B) (C:=C) p q n h x]
        exact postBlock31_assoc k K p q t n g h x
    | succ m =>
      rw [concatBlockTransport31_refl_length]
      exact concatBlock31_assoc_outer_zero_middle_succ k K p q t n m g y x

theorem concatAssocOnBlocks31_all (p q t : ℤ) (n m l : ℕ) :
    ConcatAssocOnBlocks31 k K A B C D p q t n m l := by
  have aux : ∀ (j : ℕ) (X : BoundedCoh R) (r : ℤ),
      ConcatAssocOnBlocks31 k K A B C X p q r n m j := by
    intro j
    induction j with
    | zero =>
      intro X r
      exact concatAssocOnBlocks31_zero k K (D:=X) p q r n m
    | succ j ih =>
      intro X r
      exact concatAssocOnBlocks31_succ k K (D:=X) p q r n m j ih
  exact aux l D t

#print axioms concatAssocOnBlocks31_zero
#print axioms concatAssocOnBlocks31_all
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
