import HigherReconstruction.HR42BoothCeActualInducedPrefixRetraction

/-! The same k-linear tensor range map has a coordinate left inverse.
It uses the original k-prefix projection tensored with the identity of R.
This is a degreewise statement, not an R-linear or derived comparison. -/
noncomputable section
namespace HigherReconstruction.PCTensor.Words
open HAdjoin PCTensor.Bar
open HigherReconstruction.CompletedBarUnitInsertion
open scoped TensorProduct
universe u
variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
    {Λ : Type u} [Ring Λ] [Algebra k Λ] [Algebra R Λ] [IsScalarTower k R Λ]
    (X : Data k Λ) {I : ℕ → Type u} [∀ n, DecidableEq (I n)] [DecidableEq (Sigma I)]
    (B : ∀ n, Module.Basis (I n) k (Term k R (N R X) n))
    (s : Finset (Sigma I)) (n : ℕ)

def boothActualCeStageInducedTensorLeftInverse :
    (I n →₀ R) →ₗ[k] (↥(boothActualCeStageInducedPrefix R X B s n) ⊗[k] R) :=
  (TensorProduct.map (boothActualCeStageInducedPrefixRetract R X B s n)
    (LinearMap.id : R →ₗ[k] R)).comp
      (boothCePrefixCoordinates R X B n).symm.toLinearMap

theorem boothActualCeStageInducedTensorLeftInverse_left :
    Function.LeftInverse (boothActualCeStageInducedTensorLeftInverse R X B s n)
      (boothActualCeStageInducedTensorMap R X B s n) := by
  intro z
  let e := boothCePrefixCoordinates R X B n
  let i := (boothActualCeStageInducedPrefix R X B s n).subtype
  let p := boothActualCeStageInducedPrefixRetract R X B s n
  let idR : R →ₗ[k] R := LinearMap.id
  change TensorProduct.map p idR (e.symm (e (TensorProduct.map i idR z))) = z
  rw [e.symm_apply_apply]
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x a =>
    simp only [TensorProduct.map_tmul]
    change p x.val ⊗ₜ[k] a = x ⊗ₜ[k] a
    exact congrArg (fun v : ↥(boothActualCeStageInducedPrefix R X B s n) => v ⊗ₜ[k] a)
      (boothActualCeStageInducedPrefixRetract_subtype R X B s n x)

theorem boothActualCeStageInducedTensorMap_injective :
    Function.Injective (boothActualCeStageInducedTensorMap R X B s n) :=
  (boothActualCeStageInducedTensorLeftInverse_left R X B s n).injective

#print axioms boothActualCeStageInducedTensorLeftInverse
#print axioms boothActualCeStageInducedTensorLeftInverse_left
#print axioms boothActualCeStageInducedTensorMap_injective
end HigherReconstruction.PCTensor.Words
end
