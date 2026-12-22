import HigherReconstruction.HR42BoothCePrefixCoordinates

/-! Coordinate choices for the same original bar terms do not change
the augmented differential or its read into the original word algebra. -/
noncomputable section
namespace HigherReconstruction.PCTensor.Words
open HAdjoin PCTensor.Bar
open HigherReconstruction.CompletedBarUnitInsertion
universe u
variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
    {Λ : Type u} [Ring Λ] [Algebra k Λ] [Algebra R Λ] [IsScalarTower k R Λ]
    (X : Data k Λ) {I J : ℕ → Type u} [∀ n, DecidableEq (I n)] [∀ n, DecidableEq (J n)]
    (A : ∀ n, Module.Basis (I n) k (Term k R (N R X) n))
    (B : ∀ n, Module.Basis (J n) k (Term k R (N R X) n))

def boothCePrefixChangeOfBasis (n : ℕ) : (I n →₀ R) ≃ₗ[R] (J n →₀ R) where
  toFun x := boothCePrefixCoordinates R X B n ((boothCePrefixCoordinates R X A n).symm x)
  invFun y := boothCePrefixCoordinates R X A n ((boothCePrefixCoordinates R X B n).symm y)
  left_inv x := by simp only [LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
  right_inv x := by simp only [LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
  map_add' x y := by simp only [map_add]
  map_smul' a x := by
    change boothCePrefixCoordinates R X B n ((boothCePrefixCoordinates R X A n).symm (a • x)) =
      a • boothCePrefixCoordinates R X B n ((boothCePrefixCoordinates R X A n).symm x)
    rw [boothCePrefixCoordinates_symm_smul, boothCePrefixCoordinates_smul]

theorem boothCePrefixChangeOfBasis_val (n : ℕ) (x : I n →₀ R) :
    (boothCePrefixCoordinates R X B n).symm (boothCePrefixChangeOfBasis R X A B n x) =
      (boothCePrefixCoordinates R X A n).symm x :=
  (boothCePrefixCoordinates R X B n).symm_apply_apply _

theorem boothCePrefixChangeOfBasis_D (n : ℕ) (x : I (n+1) →₀ R) :
    boothCePrefixChangeOfBasis R X A B n (boothCeCoordinateD R X A n x) =
      boothCeCoordinateD R X B n (boothCePrefixChangeOfBasis R X A B (n+1) x) := by
  apply (boothCePrefixCoordinates R X B n).symm.injective
  rw [boothCePrefixChangeOfBasis_val]
  change (boothCePrefixCoordinates R X A n).symm
      (boothCePrefixCoordinates R X A n
        (D k R (N R X) (n+1) ((boothCePrefixCoordinates R X A (n+1)).symm x))) =
    (boothCePrefixCoordinates R X B n).symm
      (boothCePrefixCoordinates R X B n
        (D k R (N R X) (n+1) ((boothCePrefixCoordinates R X B (n+1)).symm
          (boothCePrefixChangeOfBasis R X A B (n+1) x))))
  simp only [LinearEquiv.symm_apply_apply, boothCePrefixChangeOfBasis_val]

theorem boothCePrefixChangeOfBasis_aug (x : I 0 →₀ R) :
    boothCeCoordinateAugmentation R X B (boothCePrefixChangeOfBasis R X A B 0 x) =
      boothCeCoordinateAugmentation R X A x := by
  change D k R (N R X) 0 ((boothCePrefixCoordinates R X B 0).symm
        (boothCePrefixChangeOfBasis R X A B 0 x)) =
      D k R (N R X) 0 ((boothCePrefixCoordinates R X A 0).symm x)
  rw [boothCePrefixChangeOfBasis_val]

theorem boothCePrefixChangeOfBasis_word (n : ℕ) (x : I n →₀ R) :
    enc R X (n+1) ((boothCePrefixCoordinates R X B n).symm (boothCePrefixChangeOfBasis R X A B n x)) =
      enc R X (n+1) ((boothCePrefixCoordinates R X A n).symm x) :=
  congrArg (enc R X (n+1)) (boothCePrefixChangeOfBasis_val R X A B n x)

#print axioms boothCePrefixChangeOfBasis_D
#print axioms boothCePrefixChangeOfBasis_aug
#print axioms boothCePrefixChangeOfBasis_word
end HigherReconstruction.PCTensor.Words
end
