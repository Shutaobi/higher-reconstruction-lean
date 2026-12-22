import HigherReconstruction.PCBarOuterMultiplication
import HigherReconstruction.PCCompletedProduct
noncomputable section
namespace HigherReconstruction.PCTensor.Words
open HAdjoin CompletedBarUnitInsertion CompletedBarUnitLimit CompletedBarAdicTower
open CompletedBarAdicProducts CompletedBarBirthLimit CompletedBarAugmentedCone
open PCTensor.Faces PCTensor.Bar
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 220000
variable {k R Λ : Type u} [Field k] [CommRing R] [Algebra k R] [Ring Λ] [Algebra k Λ]
    [Algebra R Λ] [IsScalarTower k R Λ] (X : Data k Λ)
local notation "B" => Two k R (N R X) (M R X)
local notation "W" => Append.Term Λ B
local notation "T" => Term k R (N R X)

variable (hc : Function.Bijective (scalar R X))
variable (I : Ideal R) [IsAdicComplete I Λ]

omit [IsAdicComplete I Λ] in
theorem product_right_eq (a : Λ) (n : ℕ) (x : W n) :
    reindex W (Nat.add_zero n) (product R X hc n 0 x a) = rightOrdinary X a n x := by
  rw [first_product]
  change act R X a n x = _
  cases n <;> rfl

theorem completed_right_eq (a : Λ) (n : ℕ) (x : Finished R X I n) :
    reindex (Finished R X I) (Nat.add_zero n) (multiply R X I hc n 0 x a) =
      rightCompleted X I a n x := by
  apply test R X I
  intro j
  obtain ⟨y,hy⟩ := lift R X I j x
  have h := lift_reindex (R:=R) (X:=X) (I:=I) (Nat.add_zero n)
    (lift_multiply (R:=R) (X:=X) (I:=I) hc hy (lift_zero R X I j a))
  rw [product_right_eq X hc] at h
  refine ⟨rightOrdinary X a n y,h,?_⟩
  cases n with
  | zero =>
    change Λ at x y
    change moduleMk k R Λ I j (x*a) = moduleMk k R Λ I j (y*a)
    change moduleMk k R Λ I j x = moduleMk k R Λ I j y at hy
    have g (z : Λ) : moduleMk k R Λ I j (z*a) =
      Outer.stageMap (k:=k) I (LinearMap.mulRight R a) j (moduleMk k R Λ I j z) :=
      (Outer.stageMap_mk I (LinearMap.mulRight R a) j z).symm
    rw [g,g,hy]
  | succ q =>
    have hj (z : Finished R X I (q+1)) :
        (view R X I (q+1)).out j (rightCompleted X I a (q+1) z) =
        Outer.stageTwo (N:=N R X) I (terminalAction (R:=R) X a) q j ((view R X I (q+1)).out j z) :=
      Outer.completed_jet I (terminalAction (R:=R) X a) q j z
    change (view R X I (q+1)).out j (rightCompleted X I a (q+1) x) =
      (view R X I (q+1)).out j ((view R X I (q+1)).put (rightOrdinary X a (q+1) y))
    have hy' : (view R X I (q+1)).out j x =
        (view R X I (q+1)).out j ((view R X I (q+1)).put y) := hy
    have eq := right_compare (R:=R) X I a (q+1) y
    have ep (z : W (q+1)) : (view R X I (q+1)).put z = (map R X I).f (q+1) z :=
      put_eq R X I _ z
    have ep' : (view R X I (q+1)).put (rightOrdinary X a (q+1) y) =
        rightCompleted X I a (q+1) ((view R X I (q+1)).put y) :=
      (ep _).trans (eq.trans (congrArg _ (ep y).symm))
    exact (hj x).trans ((congrArg _ hy').trans
      ((hj _).symm.trans (congrArg ((view R X I (q+1)).out j) ep'.symm)))

/-- The genuine left and right degree-zero multiplications commute on every
completed word length, as the separately constructed outer actions do. -/
theorem completed_product_commute (a b : Λ) (n : ℕ) (x : Finished R X I n) :
    reindex (Finished R X I) (Nat.zero_add n)
      (multiply R X I hc 0 n a (reindex (Finished R X I) (Nat.add_zero n)
        (multiply R X I hc n 0 x b))) =
    reindex (Finished R X I) (Nat.add_zero n)
      (multiply R X I hc n 0 (reindex (Finished R X I) (Nat.zero_add n)
        (multiply R X I hc 0 n a x)) b) := by
  simp only [completed_left_eq, completed_right_eq]
  exact left_right X I a b n x

#print axioms product_right_eq
#print axioms completed_right_eq
#print axioms completed_product_commute
end HigherReconstruction.PCTensor.Words

