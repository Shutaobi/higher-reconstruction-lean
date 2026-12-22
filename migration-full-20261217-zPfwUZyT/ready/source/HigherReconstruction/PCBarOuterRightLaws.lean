import HigherReconstruction.PCBarOuterLaws
noncomputable section
namespace HigherReconstruction.PCTensor.Words
open HAdjoin CompletedBarUnitInsertion CompletedBarUnitLimit CompletedBarAdicTower
open CompletedBarAdicProducts CompletedBarBirthLimit CompletedBarAugmentedCone
open PCTensor.Faces PCTensor.Bar
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 200000
variable {k R Λ : Type u} [Field k] [CommRing R] [Algebra k R] [Ring Λ] [Algebra k Λ]
    [Algebra R Λ] [IsScalarTower k R Λ] (X : Data k Λ) (I : Ideal R)

omit [Algebra k R] [IsScalarTower k R Λ] in
theorem terminal_comp (a b : Λ) :
    (terminalAction (R:=R) X b).comp (terminalAction (R:=R) X a) = terminalAction (R:=R) X (a*b) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact mul_assoc x.val a b

omit [Algebra k R] [IsScalarTower k R Λ] in
theorem terminal_one : terminalAction (R:=R) X 1 = LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact mul_one x.val

theorem right_comp (a b : Λ) (n : ℕ)
    (x : Append.Term Λ (TwoK k R (N R X) (M R X) I) n) :
    rightCompleted X I b n (rightCompleted X I a n x) = rightCompleted X I (a*b) n x := by
  cases n with
  | zero => change Λ at x; change (x:Λ)*a*b = x*(a*b); exact mul_assoc (x:Λ) a b
  | succ n =>
    change Outer.completed I (terminalAction (R:=R) X b) n (Outer.completed I (terminalAction (R:=R) X a) n x) =
      Outer.completed I (terminalAction (R:=R) X (a*b)) n x
    rw [← Outer.completed_comp,terminal_comp]

theorem right_one (n : ℕ) (x : Append.Term Λ (TwoK k R (N R X) (M R X) I) n) :
    rightCompleted X I 1 n x = x := by
  cases n with
  | zero => change Λ at x; change (x:Λ)*1 = x; exact mul_one (x:Λ)
  | succ n =>
    change Outer.completed I (terminalAction (R:=R) X 1) n x = x
    rw [terminal_one,Outer.completed_id]

#print axioms right_comp
#print axioms right_one
end HigherReconstruction.PCTensor.Words

