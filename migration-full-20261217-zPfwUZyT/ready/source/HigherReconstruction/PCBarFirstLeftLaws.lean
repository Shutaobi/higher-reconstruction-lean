import HigherReconstruction.PCBarFirstAction
import HigherReconstruction.PCBarFirstLaws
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

omit [Algebra k R] [IsScalarTower k R Λ] in
theorem initial_comp (a b : Λ) :
    (initialAction (R:=R) X a).comp (initialAction (R:=R) X b) = initialAction (R:=R) X (a*b) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact (mul_assoc a b x.val).symm

omit [Algebra k R] [IsScalarTower k R Λ] in
theorem initial_one : initialAction (R:=R) X 1 = LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact one_mul x.val

theorem left_comp (a b : Λ) (n : ℕ) (x : Append.Term Λ (TwoK k R (N R X) (M R X) I) n) :
    leftCompleted X I a n (leftCompleted X I b n x) = leftCompleted X I (a*b) n x := by
  cases n with
  | zero =>
    change Λ at x; change a*(b*(x:Λ)) = (a*b)*x
    exact (mul_assoc a b x).symm
  | succ n =>
    change First.completed I (initialAction (R:=R) X a) n
      (First.completed I (initialAction (R:=R) X b) n x) =
        First.completed I (initialAction (R:=R) X (a*b)) n x
    rw [← First.completed_comp,initial_comp]

theorem left_one (n : ℕ) (x : Append.Term Λ (TwoK k R (N R X) (M R X) I) n) :
    leftCompleted X I 1 n x = x := by
  cases n with
  | zero => change Λ at x; change 1*(x:Λ) = x; exact one_mul x
  | succ n =>
    change First.completed I (initialAction (R:=R) X 1) n x = x
    rw [initial_one,First.completed_id]

#print axioms left_comp
#print axioms left_one
end HigherReconstruction.PCTensor.Words

