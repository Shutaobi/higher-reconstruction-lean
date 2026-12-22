import HigherReconstruction.PCBarOuterBalanced
import HigherReconstruction.PCBarOuterPairing
import HigherReconstruction.PCBarOuterChain
import HigherReconstruction.PCIdempotent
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

def terminalAction (a : Λ) : Module.End R (M R X) :=
  ((LinearMap.mulRight R a).comp (right R X).subtype).codRestrict (right R X) fun y => by
    change X.e * (y.val*a) = y.val*a
    rw [← mul_assoc,fixesR]

omit [Algebra k R] [IsScalarTower k R Λ] in
theorem action_pairing (a : Λ) (x : N R X) (y : M R X) :
    pairing R X x (terminalAction X a y) = LinearMap.mulRight R a (pairing R X x y) :=
  (mul_assoc x.val y.val a).symm

def rightOrdinary (a : Λ) : ∀ n, Module.End k (Append.Term Λ (Two k R (N R X) (M R X)) n)
  | 0 => (LinearMap.mulRight R a).restrictScalars k
  | n+1 => Outer.ordinary (terminalAction X a) n

def rightCompleted (a : Λ) : ∀ n, Module.End k (Append.Term Λ (TwoK k R (N R X) (M R X) I) n)
  | 0 => (LinearMap.mulRight R a).restrictScalars k
  | n+1 => Outer.completed I (terminalAction X a) n

variable [IsAdicComplete I Λ]

theorem right_compare (a : Λ) (n : ℕ) (x : Append.Term Λ (Two k R (N R X) (M R X)) n) :
    (map R X I).f n (rightOrdinary X a n x) =
      rightCompleted X I a n ((map R X I).f n x) := by
  cases n with
  | zero => rfl
  | succ n => exact Outer.completion_natural I (terminalAction X a) n x

theorem right_augmentation (a : Λ) (x : TwoK k R (N R X) (M R X) I 0) :
    Pairing.extended k I (pairing R X) (rightCompleted X I a 1 x) =
      Pairing.extended k I (pairing R X) x * a :=
  Outer.extended_natural I (terminalAction X a) (LinearMap.mulRight R a)
    (pairing R X) (action_pairing X a) x

omit [IsAdicComplete I Λ] in
theorem right_continuous (a : Λ) (q : ℕ) :
    @Continuous _ _ (fieldTop k R (N R X) (M R X) I q) (fieldTop k R (N R X) (M R X) I q)
      (rightCompleted X I a (q+1)) :=
  Outer.completed_continuous I (terminalAction X a) q

def rightComparison (a : Λ) :
    ChainMap (Append.Term Λ (TwoK k R (N R X) (M R X) I))
      (Append.Term Λ (TwoK k R (N R X) (M R X) I))
      (Append.differential (completedFaces k R (N R X) (M R X) I) (Pairing.extended k I (pairing R X)))
      (Append.differential (completedFaces k R (N R X) (M R X) I) (Pairing.extended k I (pairing R X))) where
  f := rightCompleted X I a
  comm n x := by
    cases n with
    | zero => exact (right_augmentation X I a x).symm
    | succ n => exact Outer.completed_chain I (terminalAction X a) n x

#print axioms right_compare
#print axioms right_continuous
#print axioms rightComparison
end HigherReconstruction.PCTensor.Words

