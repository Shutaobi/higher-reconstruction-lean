import HigherReconstruction.HR42BoothCeExactFiniteUnion
import HigherReconstruction.HR42BoothCeActualStageInducedTensorExact
import HigherReconstruction.CompletedBarAugmentedCone

/-! The already D-closed finite stages and their literal inclusions
form augmented chain maps in the project's existing R-linear
ChainMap interface. The (separate) augmentation object is the same
retained Ae. The inclusion also agrees with the original k-prefix
inclusion tensored with the identity, not just with its image. -/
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

private theorem boothActualCeStageD_inverseCoordinates
    (s : Finset (Sigma I)) (n : ℕ) (x : boothActualCeStageTerm R X B s (n+1)) :
    (boothCePrefixCoordinates R X B n).symm (boothActualCeStageD R X B s n x).val =
      D k R (N R X) (n+1) ((boothCePrefixCoordinates R X B (n+1)).symm x.val) := by
  have h : (boothActualCeStageD R X B s n x).val = boothCeCoordinateD R X B n x.val :=
    boothStageRestrictedD_val R (boothCeCoordinateD R X B) s n x
  exact (congrArg (fun f : I n →₀ R => (boothCePrefixCoordinates R X B n).symm f) h).trans
    ((boothCePrefixCoordinates R X B n).symm_apply_apply
      (D k R (N R X) (n+1) ((boothCePrefixCoordinates R X B (n+1)).symm x.val)))

theorem boothActualCeStageDifferential_sq
    (s : Finset (Sigma I)) (n : ℕ) (x : boothActualCeStageTerm R X B s (n+1+1)) :
    boothActualCeStageD R X B s n (boothActualCeStageD R X B s (n+1) x) = 0 := by
  apply Subtype.ext
  change (boothActualCeStageD R X B s n (boothActualCeStageD R X B s (n+1) x)).val =
    (0 : I n →₀ R)
  apply (boothCePrefixCoordinates R X B n).symm.injective
  rw [map_zero, boothActualCeStageD_inverseCoordinates R X B s n,
    boothActualCeStageD_inverseCoordinates R X B s (n+1) x]
  exact D_sq k R (N R X) (n+1) ((boothCePrefixCoordinates R X B (n+1+1)).symm x.val)

theorem boothActualCeStageAugment_differential
    (s : Finset (Sigma I)) (x : boothActualCeStageTerm R X B s 1) :
    boothActualCeStageAug R X B s (boothActualCeStageD R X B s 0 x) = 0 := by
  change D k R (N R X) 0
    ((boothCePrefixCoordinates R X B 0).symm (boothActualCeStageD R X B s 0 x).val) = 0
  rw [boothActualCeStageD_inverseCoordinates R X B s 0 x]
  exact D_sq k R (N R X) 0 ((boothCePrefixCoordinates R X B 1).symm x.val)

variable {s t : Finset (Sigma I)}
    (h : boothActualCeStageCells R X B s ⊆ boothActualCeStageCells R X B t)

/-- The original transition, with actual differential commutation. -/
def boothActualCeStageChainInclusion :
    CompletedBarAugmentedCone.ChainMap
      (fun n => ↥(boothActualCeStageTerm R X B s n))
      (fun n => ↥(boothActualCeStageTerm R X B t n))
      (boothActualCeStageD R X B s) (boothActualCeStageD R X B t) where
  f n := boothStageInclusion R h n
  comm n x := boothActualCeStageInclusion_D R X B (s:=s) (t:=t) h n x

theorem boothActualCeStageChainInclusion_augmentation :
    (boothActualCeStageAug R X B t).comp ((boothActualCeStageChainInclusion R X B (s:=s) (t:=t) h).f 0) =
      boothActualCeStageAug R X B s := by
  apply LinearMap.ext
  intro x
  exact boothActualCeStageInclusion_aug R X B (s:=s) (t:=t) h x

def boothActualCeStageInducedPrefixInclusion (n : ℕ) :
    boothActualCeStageInducedPrefix R X B s n →ₗ[k] boothActualCeStageInducedPrefix R X B t n :=
  Submodule.inclusion (fun x hx => by
    have hx' : (((B n).repr x).support : Set (I n)) ⊆
        boothStageCells (boothActualCeStageCells R X B s) n := hx
    change (((B n).repr x).support : Set (I n)) ⊆ boothStageCells (boothActualCeStageCells R X B t) n
    exact fun _ hi => h (hx' hi))

theorem boothActualCeStageChainInclusion_induced (n : ℕ)
    (z : ↥(boothActualCeStageInducedPrefix R X B s n) ⊗[k] R) :
    (((boothActualCeStageChainInclusion R X B (s:=s) (t:=t) h).f n)
      ⟨boothActualCeStageInducedTensorMap R X B s n z,
        boothActualCeStageInducedTensorMap_mem R X B s n z⟩).val =
      boothActualCeStageInducedTensorMap R X B t n
        (TensorProduct.map (boothActualCeStageInducedPrefixInclusion R X B (s:=s) (t:=t) h n)
          (LinearMap.id : R →ₗ[k] R) z) := by
  change boothActualCeStageInducedTensorMap R X B s n z =
    boothActualCeStageInducedTensorMap R X B t n
      (TensorProduct.map (boothActualCeStageInducedPrefixInclusion R X B (s:=s) (t:=t) h n)
        (LinearMap.id : R →ₗ[k] R) z)
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x a =>
    rw [TensorProduct.map_tmul, LinearMap.id_apply]
    apply Finsupp.ext
    intro i
    exact (boothActualCeStageInducedTensorMap_tmul_apply R X B s n x a i).trans
      (boothActualCeStageInducedTensorMap_tmul_apply R X B t n
        (boothActualCeStageInducedPrefixInclusion R X B (s:=s) (t:=t) h n x) a i).symm

#print axioms boothActualCeStageDifferential_sq
#print axioms boothActualCeStageAugment_differential
#print axioms boothActualCeStageChainInclusion
#print axioms boothActualCeStageChainInclusion_augmentation
#print axioms boothActualCeStageChainInclusion_induced
end HigherReconstruction.PCTensor.Words
end
