import HigherReconstruction.HR67GZAugmentedLengthPaths
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.Finsupp.LSum

/-! One actual tensor block of the complete word chart: a prescribed
left/middle/right set of original labels, with the same path coordinates.
Over the split vertex algebra the surviving middle block is a tensor
over its copy of k. This file treats that block, not yet the full
balanced tensor over the product of all vertex fields. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords
open CompletedQuotient
open scoped Classical TensorProduct
universe u
variable {k A B C : Type u} [Field k]

private def blockCoordMap (e : A × B ≃ C) : (B →₀ A →₀ k) →ₗ[k] (C → k) where
  toFun x p := x (e.symm p).2 (e.symm p).1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def blockCoordEquiv [Finite A] [Finite B] (e : A × B ≃ C) :
    (B →₀ A →₀ k) ≃ₗ[k] (C → k) := by
  refine LinearEquiv.ofBijective (blockCoordMap (k:=k) e) ⟨?_, ?_⟩
  · intro x y h
    apply Finsupp.ext
    intro b
    apply Finsupp.ext
    intro a
    have h' := congrFun h (e (a,b))
    change x (e.symm (e (a,b))).2 (e.symm (e (a,b))).1 =
      y (e.symm (e (a,b))).2 (e.symm (e (a,b))).1 at h'
    rw [e.symm_apply_apply] at h'
    exact h'
  · intro f
    letI : Fintype A := Fintype.ofFinite A
    letI : Fintype B := Fintype.ofFinite B
    let eA : (A →₀ k) ≃ (A → k) := Finsupp.equivFunOnFinite
    let eB : (B →₀ A →₀ k) ≃ (B → A →₀ k) := Finsupp.equivFunOnFinite
    let g : B → A →₀ k := fun b => eA.symm (fun a => f (e (a,b)))
    let y : B →₀ A →₀ k := eB.symm g
    refine ⟨y, ?_⟩
    funext p
    change y (e.symm p).2 (e.symm p).1 = f p
    have hy (b : B) : y b = g b := congrFun (eB.apply_symm_apply g) b
    have hg (a : A) (b : B) : g b a = f (e (a,b)) :=
      congrFun (eA.apply_symm_apply (fun a' => f (e (a',b)))) a
    rw [hy, hg]
    exact congrArg f (e.apply_symm_apply p)

private theorem blockCoordEquiv_apply [Finite A] [Finite B] (e : A × B ≃ C)
    (x : B →₀ A →₀ k) (p : C) : blockCoordEquiv e x p = x (e.symm p).2 (e.symm p).1 := rfl

variable {I J : Type u} [Fintype I] [Fintype J] (q : GradedQuiver I J)

omit [Fintype I] in
private theorem endpointArrow_finite (i m : I) : Finite (EndpointArrow q i m) :=
  Finite.of_injective (fun a : EndpointArrow q i m => a.val) Subtype.val_injective

/-- Actual tensor of the two finite endpoint blocks, read in the original
length-(n+1) path block with the same three endpoints. -/
def firstEndpointBlockTensor (n : ℕ) (i m j : I) :
    ((EndpointArrow q i m →₀ k) ⊗[k] (EndpointLengthPath q n m j →₀ k)) ≃ₗ[k]
      (FirstEndpointPiece q n i m j → k) := by
  letI : Finite (EndpointArrow q i m) := endpointArrow_finite q i m
  letI : Finite (EndpointLengthPath q n m j) := endpointLengthPaths_finite q n m j
  exact TensorProduct.finsuppScalarRight k (EndpointArrow q i m →₀ k) (EndpointLengthPath q n m j) ≪≫ₗ
    blockCoordEquiv (firstEndpointEquiv q n i m j)

theorem firstEndpointBlockTensor_pure_coeff (n : ℕ) (i m j : I)
    (x : EndpointArrow q i m →₀ k) (y : EndpointLengthPath q n m j →₀ k)
    (a : EndpointArrow q i m) (p : EndpointLengthPath q n m j) :
    firstEndpointBlockTensor q n i m j (x ⊗ₜ[k] y) (firstEndpointEquiv q n i m j (a,p)) =
      y p * x a := by
  letI : Finite (EndpointArrow q i m) := endpointArrow_finite q i m
  letI : Finite (EndpointLengthPath q n m j) := endpointLengthPaths_finite q n m j
  let e := firstEndpointEquiv q n i m j
  change blockCoordEquiv (k:=k) e
      (TensorProduct.finsuppScalarRight k (EndpointArrow q i m →₀ k)
        (EndpointLengthPath q n m j) (x ⊗ₜ[k] y)) (e (a,p)) = _
  rw [blockCoordEquiv_apply, e.symm_apply_apply,
    TensorProduct.finsuppScalarRight_apply_tmul_apply]
  all_goals rfl

theorem firstEndpointBlockTensor_basis_coeff (n : ℕ) (i m j : I)
    (a a' : EndpointArrow q i m) (p p' : EndpointLengthPath q n m j) :
    firstEndpointBlockTensor q n i m j
      (Finsupp.single a (1 : k) ⊗ₜ[k] Finsupp.single p 1)
      (firstEndpointEquiv q n i m j (a',p')) =
      if a' = a ∧ p' = p then 1 else 0 := by
  rw [firstEndpointBlockTensor_pure_coeff]
  by_cases ha : a' = a
  · subst a'
    by_cases hp : p' = p
    · subst p'
      simp
    · rw [Finsupp.single_eq_of_ne hp]
      simp [hp]
  · rw [Finsupp.single_eq_of_ne ha]
    simp [ha]

#print axioms firstEndpointBlockTensor
#print axioms firstEndpointBlockTensor_pure_coeff
#print axioms firstEndpointBlockTensor_basis_coeff
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
