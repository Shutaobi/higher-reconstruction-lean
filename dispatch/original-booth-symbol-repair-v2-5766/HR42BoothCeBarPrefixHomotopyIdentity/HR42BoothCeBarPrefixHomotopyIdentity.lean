import HigherReconstruction.HR42BoothCePrependContraction
import HigherReconstruction.PCWordDiff

/-! The contraction of the original e-part at the level of the
augmented bar. Removing the augmentation leaves exactly the single
bottom defect needed for the projective-replacement cone. -/
noncomputable section
namespace HigherReconstruction.PCTensor.Words
open HAdjoin PCTensor.Bar
open HigherReconstruction.CompletedBarUnitInsertion
open scoped TensorProduct
universe u
variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
    {Λ : Type u} [Ring Λ] [Algebra k Λ] [Algebra R Λ] [IsScalarTower k R Λ]
    (X : Data k Λ)

def boothCeLeftEZero : N R X →ₗ[R] N R X :=
  (((LinearMap.mul R Λ) X.e).comp (left R X).subtype).codRestrict
    (left R X) (fun x => by
      change (X.e * x.val) * X.e = X.e * x.val
      rw [mul_assoc, fixesL R X x])

def boothCeLeftE : ∀ n, Term k R (N R X) n →ₗ[k] Term k R (N R X) n
  | 0 => (boothCeLeftEZero R X).restrictScalars k
  | n+1 => TensorProduct.map (boothCeLeftE n) (LinearMap.id : R →ₗ[k] R)

theorem boothCeLeftE_tmul (n : ℕ) (x : Term k R (N R X) n) (a : R) :
    boothCeLeftE R X (n+1) (x ⊗ₜ[k] a) = boothCeLeftE R X n x ⊗ₜ[k] a :=
  TensorProduct.map_tmul (boothCeLeftE R X n) (LinearMap.id : R →ₗ[k] R) x a

theorem boothCeLeftE_word (n : ℕ) (x : Term k R (N R X) n) :
    enc R X n (boothCeLeftE R X n x) = X.i X.e * enc R X n x := by
  induction n with
  | zero =>
    rw [enc_zero, enc_zero]
    change X.i (X.e * x.val) = X.i X.e * X.i x.val
    exact map_mul X.i _ _
  | succ n ih =>
    change Term k R (N R X) n ⊗[k] R at x
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero, mul_zero]
    | add x y hx hy => simp only [map_add, mul_add, hx, hy]
    | tmul x a =>
      rw [boothCeLeftE_tmul, enc_succ, enc_succ, ih]
      simp only [mul_assoc]

theorem boothCeAugmentedPrepend_d (hc : Function.Bijective (scalar R X))
    (n : ℕ) (x : Term k R (N R X) (n+1)) :
    D k R (N R X) (n+1) (boothCePrepend R X hc (n+1) x) +
      boothCePrepend R X hc n (D k R (N R X) n x) = boothCeLeftE R X (n+1) x := by
  apply boothCePositiveRead_injective R X hc n
  apply Subtype.ext
  rw [boothCePositiveRead_val, boothCePositiveRead_val, map_add,
    ← d_enc R X (n+1) (boothCePrepend R X hc (n+1) x)]
  rw [boothCePrepend_read, boothCePrepend_read, ← d_enc R X n x, boothCeLeftE_word]
  rw [X.leibniz X.hc (enc R X (n+1) x), X.d_h, X.sign_h]
  let a : X.Q := X.i X.e * enc R X (n+1) x
  let w : X.Q := X.d (enc R X (n+1) x)
  change (a + (-X.hc) * w) + X.hc * w = a
  calc
    _ = a + ((-X.hc) * w + X.hc * w) := add_assoc _ _ _
    _ = a + ((-X.hc + X.hc) * w) :=
      congrArg (fun b : X.Q => a + b) (add_mul (-X.hc) X.hc w).symm
    _ = _ := by rw [neg_add_cancel, zero_mul, add_zero]

theorem boothCeUnaugmentedPrepend_bottom (hc : Function.Bijective (scalar R X))
    (x : Term k R (N R X) 1) :
    D k R (N R X) 1 (boothCePrepend R X hc 1 x) +
      (eL R X ⊗ₜ[k] boothCeColumnScalarRead R X hc (D k R (N R X) 0 x)) =
        boothCeLeftE R X 1 x :=
  boothCeAugmentedPrepend_d R X hc 0 x


theorem boothCePrependAugmentationDefect_tmul (hc : Function.Bijective (scalar R X))
    (x : N R X) (a : R) :
    boothCePrepend R X hc 0 (D k R (N R X) 0 (x ⊗ₜ[k] a)) =
      eL R X ⊗ₜ[k] (boothCeColumnScalarRead R X hc x * a) := by
  change eL R X ⊗ₜ[k] boothCeColumnScalarRead R X hc (a • x) =
    eL R X ⊗ₜ[k] (boothCeColumnScalarRead R X hc x * a)
  have h : boothCeColumnScalarRead R X hc (a • x) =
      a • boothCeColumnScalarRead R X hc x :=
    ((coefficient R X hc).toLinearMap.comp (boothCeColumnToCorner R X)).map_smul a x
  rw [h]
  change eL R X ⊗ₜ[k] (a * boothCeColumnScalarRead R X hc x) =
    eL R X ⊗ₜ[k] (boothCeColumnScalarRead R X hc x * a)
  rw [mul_comm a]

theorem boothCeUnaugmentedPrepend_bottom_tmul (hc : Function.Bijective (scalar R X))
    (x : N R X) (a : R) :
    D k R (N R X) 1 (boothCePrepend R X hc 1 (x ⊗ₜ[k] a)) =
      boothCeLeftE R X 1 (x ⊗ₜ[k] a) -
        (eL R X ⊗ₜ[k] (boothCeColumnScalarRead R X hc x * a)) := by
  apply eq_sub_of_add_eq
  rw [← boothCePrependAugmentationDefect_tmul R X hc x a]
  exact boothCeAugmentedPrepend_d R X hc 0 (x ⊗ₜ[k] a)

#print axioms boothCePrependAugmentationDefect_tmul
#print axioms boothCeUnaugmentedPrepend_bottom_tmul
#print axioms boothCeLeftE_word
#print axioms boothCeAugmentedPrepend_d
#print axioms boothCeUnaugmentedPrepend_bottom
end HigherReconstruction.PCTensor.Words
end
