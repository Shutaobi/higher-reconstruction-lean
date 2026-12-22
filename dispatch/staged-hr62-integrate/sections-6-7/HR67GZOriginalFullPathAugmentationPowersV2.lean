import HigherReconstruction.GYOrder
import HigherReconstruction.HR67GZOriginalFullPathAugmentationIdeal
import HigherReconstruction.HR67GZOriginalFirstSuffixFloorSucc

/-! On the full original convolution ring, algebraic powers of the
augmentation ideal are exactly the word-length tails. Each reverse
inclusion uses a finite sum over the alphabet and complete suffix
series, not closure of an ideal or cohomological truncation. -/

noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open CompletedQuotient CompletedGinzburg Literal
open scoped Classical BigOperators

universe u
variable {k I J : Type u} [Field k] [Fintype J] (q : GradedQuiver I J)

attribute [local instance] originalFullPathRingInst originalFullPathAlgebraInst

local notation "A" => OriginalFullPathRing k q
local notation "𝔞" => originalFullPathAugmentationIdeal (k:=k) q

theorem originalFullPathAugmentationIdeal_pow_iff (n : ℕ) (x : A) :
    x ∈ 𝔞 ^ n ↔ OriginalLengthFloor n (show q.Path → k from x) := by
  induction n generalizing x with
  | zero =>
      rw [Submodule.pow_zero, Ideal.one_eq_top]
      exact ⟨fun _ _ hp => (Nat.not_lt_zero _ hp).elim, fun _ => Submodule.mem_top⟩
  | succ n ih =>
      rw [Ideal.IsTwoSided.pow_succ]
      constructor
      · intro hx
        refine Submodule.mul_induction_on hx ?_ ?_
        · intro y hy z hz
          change OriginalLengthFloor (n+1) (prod y z)
          rw [Nat.add_comm n 1]
          exact originalLengthFloor_prod
            ((originalFullPathAugmentationIdeal_mem q y).mp hy) ((ih z).mp hz)
        · intro y z hy hz p hp
          change y p + z p = 0
          rw [hy p hp, hz p hp, add_zero]
      · intro hx
        have hx₁ : OriginalLengthFloor 1 (show q.Path → k from x) :=
          fun p hp => hx p (lt_of_lt_of_le hp (Nat.succ_le_succ (Nat.zero_le n)))
        let l : J → A := fun a => Literal.atom (k:=k) (q:=q) (q.src a) [a]
        let r : J → A := fun a => originalFirstSuffix x a
        have hd : x = ∑ a : J, l a * r a := by
          change (show q.Path → k from x) =
            ∑ a : J, prod (Literal.atom (k:=k) (q:=q) (q.src a) [a]) (originalFirstSuffix x a)
          exact originalFirstSuffix_factorization x hx₁
        rw [hd]
        refine Submodule.sum_mem _ fun a _ => ?_
        have hla : OriginalLengthFloor 1 (show q.Path → k from l a) := by
          change OriginalLengthFloor ([a] : List J).length
            (Literal.atom (k:=k) (q:=q) (q.src a) [a])
          exact originalLengthFloor_atom (k:=k) (q:=q) (q.src a) [a]
        exact Ideal.mul_mem_mul ((originalFullPathAugmentationIdeal_mem q (l a)).mpr hla)
          ((ih (r a)).mpr (originalFirstSuffix_floor_succ n x hx a))

#print axioms originalFullPathAugmentationIdeal_pow_iff
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
