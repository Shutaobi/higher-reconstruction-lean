import HigherReconstruction.HR42BoothCeWordScalar

/-! On the actual ordinary h-word quotient, the shifted bar term
is exactly its right-e fixed degree. This uses the original word
normal form and both inverses of the final scalar coefficient. -/
noncomputable section
namespace HigherReconstruction.PCTensor.Words
open HAdjoin PCTensor.Bar PCTensor.Faces
open HigherReconstruction.CompletedBarUnitInsertion
open scoped TensorProduct
universe u
variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
    {Λ : Type u} [Ring Λ] [Algebra k Λ] [Algebra R Λ] [IsScalarTower k R Λ]
    (X : Data k Λ)

def boothCePrefixIntoPair (n : ℕ) :
    Term k R (N R X) (n+1) →ₗ[k] Two k R (N R X) (M R X) n :=
  TensorProduct.map (LinearMap.id : Term k R (N R X) n →ₗ[k] Term k R (N R X) n)
    (boothCeScalarRight R X)

theorem boothCePrefixIntoPair_tmul (n : ℕ) (x : Term k R (N R X) n) (a : R) :
    boothCePrefixIntoPair R X n (x ⊗ₜ[k] a) =
      x ⊗ₜ[k] boothCeScalarRight R X a := by
  change TensorProduct.map (LinearMap.id : Term k R (N R X) n →ₗ[k] Term k R (N R X) n)
    (boothCeScalarRight R X) (x ⊗ₜ[k] a) = x ⊗ₜ[k] (boothCeScalarRight R X) a
  exact TensorProduct.map_tmul (LinearMap.id : Term k R (N R X) n →ₗ[k] Term k R (N R X) n)
    (boothCeScalarRight R X) x a

theorem boothCeEncodePrefix (n : ℕ) (t : Term k R (N R X) (n+1)) :
    encode R X (n+1) (boothCePrefixIntoPair R X n t) = enc R X (n+1) t := by
  change Term k R (N R X) n ⊗[k] R at t
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul x a =>
    rw [boothCePrefixIntoPair_tmul, encode_succ, enc_succ, boothCeScalarRight_val]

variable (hc : Function.Bijective (scalar R X))

def boothCePrefixFromPair (n : ℕ) :
    Two k R (N R X) (M R X) n →ₗ[k] Term k R (N R X) (n+1) :=
  TensorProduct.map (LinearMap.id : Term k R (N R X) n →ₗ[k] Term k R (N R X) n)
    (boothCeScalarRead R X hc)

theorem boothCePrefixFromPair_tmul (n : ℕ) (x : Term k R (N R X) n) (a : M R X) :
    boothCePrefixFromPair R X hc n (x ⊗ₜ[k] a) =
      x ⊗ₜ[k] boothCeScalarRead R X hc a := by
  change TensorProduct.map (LinearMap.id : Term k R (N R X) n →ₗ[k] Term k R (N R X) n)
    (boothCeScalarRead R X hc) (x ⊗ₜ[k] a) = x ⊗ₜ[k] (boothCeScalarRead R X hc) a
  exact TensorProduct.map_tmul (LinearMap.id : Term k R (N R X) n →ₗ[k] Term k R (N R X) n)
    (boothCeScalarRead R X hc) x a

theorem boothCePrefix_split (n : ℕ) (t : Term k R (N R X) (n+1)) :
    boothCePrefixFromPair R X hc n (boothCePrefixIntoPair R X n t) = t := by
  change Term k R (N R X) n ⊗[k] R at t
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul x a =>
    rw [boothCePrefixIntoPair_tmul, boothCePrefixFromPair_tmul, boothCeScalarRead_right]

theorem boothCePair_project (n : ℕ) (t : Two k R (N R X) (M R X) n) :
    encode R X (n+1) (boothCePrefixIntoPair R X n (boothCePrefixFromPair R X hc n t)) =
      encode R X (n+1) t * X.i X.e := by
  change Term k R (N R X) n ⊗[k] M R X at t
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero, zero_mul]
  | add a b ha hb => simp only [map_add, add_mul, ha, hb]
  | tmul x a =>
    rw [boothCePrefixFromPair_tmul, boothCePrefixIntoPair_tmul, encode_succ, encode_succ,
      boothCeScalarRight_read, map_mul]
    exact (mul_assoc _ _ _).symm

def boothCePositiveRead (n : ℕ) :
    Term k R (N R X) (n+1) →ₗ[k] ↥(X.piece (n+1) ⊓ boothCeRightFixed X) :=
  (enc R X (n+1)).codRestrict _ (fun t => ⟨enc_piece R X (n+1) t, enc_fix R X (n+1) t⟩)

theorem boothCePositiveRead_val (n : ℕ) (t : Term k R (N R X) (n+1)) :
    (boothCePositiveRead R X n t).val = enc R X (n+1) t := rfl

theorem boothCePositiveRead_injective (hc : Function.Bijective (scalar R X)) (n : ℕ) :
    Function.Injective (boothCePositiveRead R X n) := by
  intro a b h
  have e : normal R X hc (n+1) (boothCePrefixIntoPair R X n a) =
      normal R X hc (n+1) (boothCePrefixIntoPair R X n b) := by
    apply Subtype.ext
    rw [normal_val, normal_val, boothCeEncodePrefix, boothCeEncodePrefix]
    exact congrArg Subtype.val h
  have ef := (normal R X hc (n+1)).injective e
  simpa only [boothCePrefix_split] using congrArg (boothCePrefixFromPair R X hc n) ef

theorem boothCePositiveRead_surjective (hc : Function.Bijective (scalar R X)) (n : ℕ) :
    Function.Surjective (boothCePositiveRead R X n) := by
  intro z
  let w : X.piece (n+1) := ⟨z.val, z.property.1⟩
  let v := (normal R X hc (n+1)).symm w
  have ev : encode R X (n+1) v = z.val := by
    rw [← normal_val R X hc]
    exact congrArg Subtype.val ((normal R X hc (n+1)).apply_symm_apply w)
  refine ⟨boothCePrefixFromPair R X hc n v, Subtype.ext ?_⟩
  change enc R X (n+1) (boothCePrefixFromPair R X hc n v) = z.val
  rw [← boothCeEncodePrefix R X, boothCePair_project R X hc, ev]
  exact z.property.2

def boothCePositiveTermEquiv (hc : Function.Bijective (scalar R X)) (n : ℕ) :
    Term k R (N R X) (n+1) ≃ₗ[k] ↥(X.piece (n+1) ⊓ boothCeRightFixed X) :=
  LinearEquiv.ofBijective (boothCePositiveRead R X n)
    ⟨boothCePositiveRead_injective R X hc n, boothCePositiveRead_surjective R X hc n⟩

theorem boothCePositiveTermEquiv_val (n : ℕ) (t : Term k R (N R X) (n+1)) :
    (boothCePositiveTermEquiv R X hc n t).val = enc R X (n+1) t := rfl

#print axioms boothCePair_project
#print axioms boothCePositiveTermEquiv
#print axioms boothCePositiveTermEquiv_val
end HigherReconstruction.PCTensor.Words
end
