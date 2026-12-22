import HigherReconstruction.DiagonalBRTVBoundedQuotientConcatInternalLeibnizSucc31
import HigherReconstruction.DiagonalBRTVBoundedQuotientConcatLeftZeroInternal31

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open scoped TensorProduct DirectSum
open BoundedCoh
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B C : BoundedCoh R}

theorem concatInternalLeibniz31_zero (n : ℕ) (p q : ℤ) :
    ConcatInternalLeibniz31 k K A B C n 0 p q := by
  intro y x
  cases y with
  | up g =>
    have z : internalN k K B 0 C q (ULift.up g) = ULift.up (delta q g) := rfl
    rw [z]
    simp only [concatBlock31_zero]
    exact leftZeroInternal31 k K g n p x

theorem concatInternalLeibniz31 (n m : ℕ) (p q : ℤ) :
    ConcatInternalLeibniz31 k K A B C n m p q := by
  have aux : ∀ (j : ℕ) (X : BoundedCoh R) (r : ℤ), ConcatInternalLeibniz31 k K A B X n j p r := by
    intro j
    induction j with
    | zero =>
      intro X r
      exact concatInternalLeibniz31_zero k K (C:=X) n p r
    | succ j ih =>
      intro X r
      exact concatInternalLeibniz31_succ k K (C:=X) n j p r ih
  exact aux m C q

#print axioms concatInternalLeibniz31_zero
#print axioms concatInternalLeibniz31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
