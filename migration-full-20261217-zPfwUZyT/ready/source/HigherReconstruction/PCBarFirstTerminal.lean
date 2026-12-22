import HigherReconstruction.PCBarFirstAction
import HigherReconstruction.PCBarFirstCompare
import HigherReconstruction.PCBarFirstChain
import HigherReconstruction.PCBarFirstBalance
noncomputable section
namespace HigherReconstruction.PCTensor.Words
open HAdjoin CompletedBarUnitInsertion CompletedBarUnitLimit CompletedBarAdicTower
open CompletedBarAdicProducts CompletedBarBirthLimit CompletedBarAugmentedCone
open PCTensor.Faces PCTensor.Bar
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000
variable {k R Λ : Type u} [Field k] [CommRing R] [Algebra k R] [Ring Λ] [Algebra k Λ]
    [Algebra R Λ] [IsScalarTower k R Λ] (X : Data k Λ) (I : Ideal R)

variable [IsAdicComplete I Λ]

theorem left_compare (a : Λ) (n : ℕ) (x : Append.Term Λ (Two k R (N R X) (M R X)) n) :
    (map R X I).f n (leftOrdinary X a n x) =
      leftCompleted X I a n ((map R X I).f n x) := by
  cases n with
  | zero => rfl
  | succ n => exact First.completion_natural I (initialAction X a) n x

def leftComparison (a : Λ) :
    ChainMap (Append.Term Λ (TwoK k R (N R X) (M R X) I))
      (Append.Term Λ (TwoK k R (N R X) (M R X) I))
      (Append.differential (completedFaces k R (N R X) (M R X) I) (Pairing.extended k I (pairing R X)))
      (Append.differential (completedFaces k R (N R X) (M R X) I) (Pairing.extended k I (pairing R X))) where
  f := leftCompleted X I a
  comm n x := by
    cases n with
    | zero => exact (left_augmentation X I a x).symm
    | succ n => exact First.completed_chain I (initialAction X a) n x

theorem bimodule_compare (a b : Λ) (n : ℕ)
    (x : Append.Term Λ (Two k R (N R X) (M R X)) n) :
    (map R X I).f n (leftOrdinary X a n (rightOrdinary X b n x)) =
      leftCompleted X I a n (rightCompleted X I b n ((map R X I).f n x)) := by
  exact (left_compare X I a n (rightOrdinary X b n x)).trans
    (congrArg (leftCompleted X I a n) (right_compare X I b n x))

theorem bimodule_augmentation (a b : Λ) (x : TwoK k R (N R X) (M R X) I 0) :
    Pairing.extended k I (pairing R X) (leftCompleted X I a 1 (rightCompleted X I b 1 x)) =
      a * Pairing.extended k I (pairing R X) x * b := by
  rw [left_augmentation,right_augmentation,mul_assoc]

omit [IsAdicComplete I Λ] in
theorem ordinary_left_right (a b : Λ) (n : ℕ) (x : Append.Term Λ (Two k R (N R X) (M R X)) n) :
    leftOrdinary X a n (rightOrdinary X b n x) =
      rightOrdinary X b n (leftOrdinary X a n x) := by
  cases n with
  | zero =>
    change Λ at x
    change a*((x:Λ)*b) = (a*x)*b
    exact (mul_assoc a x b).symm
  | succ n =>
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul x y => rfl

#print axioms bimodule_augmentation
#print axioms bimodule_compare
#print axioms left_compare
#print axioms leftComparison
#print axioms ordinary_left_right
end HigherReconstruction.PCTensor.Words

