import HigherReconstruction.PCWordDiff
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! In a basis of the actual original bar prefixes, the next induced
module is the finitely supported coefficient module over R. Its
differential and augmentation below are the original h-word
differential, not an independent model offered as a premise. -/
noncomputable section
namespace HigherReconstruction.PCTensor.Words
open HAdjoin PCTensor.Bar PCTensor.Faces
open HigherReconstruction.CompletedBarUnitInsertion
open scoped TensorProduct
universe u
variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
    {Λ : Type u} [Ring Λ] [Algebra k Λ] [Algebra R Λ] [IsScalarTower k R Λ]
    (X : Data k Λ) {I : ℕ → Type u} [∀ n, DecidableEq (I n)]
    (B : ∀ n, Module.Basis (I n) k (Term k R (N R X) n))

def boothCePrefixCoordinates (n : ℕ) :
    Term k R (N R X) (n+1) ≃ₗ[k] (I n →₀ R) :=
  TensorProduct.equivFinsuppOfBasisLeft (B n)

theorem boothCePrefixCoordinates_smul (n : ℕ) (x : Term k R (N R X) (n+1)) (a : R) :
    boothCePrefixCoordinates R X B n (rightAct k R (N R X) (n+1) x a) =
      a • boothCePrefixCoordinates R X B n x := by
  change Term k R (N R X) n ⊗[k] R at x
  induction x using TensorProduct.induction_on with
  | zero => simp only [rightAct_zero_arg, map_zero, smul_zero]
  | add x y hx hy =>
    calc
      _ = boothCePrefixCoordinates R X B n
          (rightAct k R (N R X) (n+1) x a + rightAct k R (N R X) (n+1) y a) :=
        congrArg (boothCePrefixCoordinates R X B n) (rightAct_add k R (N R X) (n+1) x y a)
      _ = boothCePrefixCoordinates R X B n (rightAct k R (N R X) (n+1) x a) +
          boothCePrefixCoordinates R X B n (rightAct k R (N R X) (n+1) y a) :=
        (boothCePrefixCoordinates R X B n).map_add _ _
      _ = a • boothCePrefixCoordinates R X B n x + a • boothCePrefixCoordinates R X B n y :=
        congrArg₂ (· + ·) hx hy
      _ = a • (boothCePrefixCoordinates R X B n x + boothCePrefixCoordinates R X B n y) :=
        (smul_add a _ _).symm
      _ = _ := (congrArg (fun z : I n →₀ R => a • z)
        ((boothCePrefixCoordinates R X B n).map_add x y)).symm
  | tmul z r =>
    rw [rightAct_succ]
    apply Finsupp.ext
    intro i
    change (TensorProduct.equivFinsuppOfBasisLeft (B n)) (z ⊗ₜ[k] (r*a)) i =
      (a • ((TensorProduct.equivFinsuppOfBasisLeft (B n)) (z ⊗ₜ[k] r))) i
    rw [Finsupp.smul_apply, TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply,
      TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply]
    change (B n).repr z i • (r*a) = a * ((B n).repr z i • r)
    exact (smul_mul_assoc ((B n).repr z i) r a).symm.trans (mul_comm _ _)

theorem boothCePrefixCoordinates_symm_smul (n : ℕ) (x : I n →₀ R) (a : R) :
    (boothCePrefixCoordinates R X B n).symm (a • x) =
      rightAct k R (N R X) (n+1) ((boothCePrefixCoordinates R X B n).symm x) a := by
  apply (boothCePrefixCoordinates R X B n).injective
  rw [boothCePrefixCoordinates_smul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

def boothCeCoordinateD (n : ℕ) : (I (n+1) →₀ R) →ₗ[R] (I n →₀ R) where
  toFun x := boothCePrefixCoordinates R X B n
    (D k R (N R X) (n+1) ((boothCePrefixCoordinates R X B (n+1)).symm x))
  map_add' x y := by simp only [map_add]
  map_smul' a x := by
    change boothCePrefixCoordinates R X B n
        (D k R (N R X) (n+1) ((boothCePrefixCoordinates R X B (n+1)).symm (a • x))) =
      a • boothCePrefixCoordinates R X B n
        (D k R (N R X) (n+1) ((boothCePrefixCoordinates R X B (n+1)).symm x))
    rw [boothCePrefixCoordinates_symm_smul, D_rightAct, boothCePrefixCoordinates_smul]

def boothCeCoordinateAugmentation : (I 0 →₀ R) →ₗ[R] N R X where
  toFun x := D k R (N R X) 0 ((boothCePrefixCoordinates R X B 0).symm x)
  map_add' x y := by simp only [map_add]
  map_smul' a x := by
    change D k R (N R X) 0 ((boothCePrefixCoordinates R X B 0).symm (a • x)) =
      a • D k R (N R X) 0 ((boothCePrefixCoordinates R X B 0).symm x)
    rw [boothCePrefixCoordinates_symm_smul, D_rightAct, rightAct_zero]

theorem boothCeCoordinateD_raw (n : ℕ) (x : I (n+1) →₀ R) :
    enc R X (n+1) ((boothCePrefixCoordinates R X B n).symm (boothCeCoordinateD R X B n x)) =
      X.d (enc R X (n+1+1) ((boothCePrefixCoordinates R X B (n+1)).symm x)) := by
  change enc R X (n+1) ((boothCePrefixCoordinates R X B n).symm
    (boothCePrefixCoordinates R X B n
      (D k R (N R X) (n+1) ((boothCePrefixCoordinates R X B (n+1)).symm x)))) = _
  rw [LinearEquiv.symm_apply_apply, d_enc]

theorem boothCeCoordinateAugmentation_raw (x : I 0 →₀ R) :
    X.i (boothCeCoordinateAugmentation R X B x).val =
      X.d (enc R X 1 ((boothCePrefixCoordinates R X B 0).symm x)) := by
  calc
    _ = enc R X 0 (D k R (N R X) 0 ((boothCePrefixCoordinates R X B 0).symm x)) :=
      (enc_zero R X _).symm
    _ = _ := (d_enc R X 0 _).symm

#print axioms boothCePrefixCoordinates_smul
#print axioms boothCeCoordinateD_raw
#print axioms boothCeCoordinateAugmentation_raw
end HigherReconstruction.PCTensor.Words
end
