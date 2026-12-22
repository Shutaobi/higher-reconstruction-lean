import HigherReconstruction.DiagonalBRTVBoundedQuotientConcatBlock31
import HigherReconstruction.DiagonalBRTVBoundedQuotientConcatLayerTransport31
import HigherReconstruction.DiagonalBRTVBoundedQuotientMergeN

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open scoped TensorProduct DirectSum
open BoundedCoh
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B C : BoundedCoh R}

theorem concatMergeLeftDegree31 (p q : ℤ) : p+(q+1) = (p+q)+1 := by omega
theorem concatMergeRightDegree31 (p q : ℤ) : (p+1)+q = (p+q)+1 := by omega
theorem concatMergeLength31 (n m : ℕ) : n+(m+1) = (n+1)+m := by omega

def ConcatMergeLeibniz31 (A B C : BoundedCoh R) (n m : ℕ) (p q : ℤ) : Prop :=
  ∀ (y : (block k K B (m+1) C q : Type (u+1))) (x : (block k K A (n+1) B p : Type (u+1))),
    mergeN k K A ((n+1)+m) C (p+q) (concatBlock31 k K A B (m+1) C (n+1) p q y x) =
      concatBlockTransport31 k K (A:=A) (B:=C) (rfl : (n+1)+m=(n+1)+m) (concatMergeLeftDegree31 p q)
        (concatBlock31 k K A B m C (n+1) p (q+1) (mergeN k K B m C q y) x) +
      degreeSign k q • concatBlockTransport31 k K (A:=A) (B:=C) (concatMergeLength31 n m) (concatMergeRightDegree31 p q)
        (concatBlock31 k K A B (m+1) C n (p+1) q y (mergeN k K A n B p x))

theorem concatMergeHeadShift31 (p q r : ℤ) :
    degreeSign k ((p+q)+1-(p+r)) = degreeSign k (q+1-r) :=
  congrArg (degreeSign k) (by omega)

#print axioms concatMergeLeftDegree31
#print axioms concatMergeRightDegree31
#print axioms concatMergeLength31
#print axioms ConcatMergeLeibniz31
#print axioms concatMergeHeadShift31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
