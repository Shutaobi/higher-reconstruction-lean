import HigherReconstruction.PCBarFirstTerminal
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

theorem encode_first_prefix (a : Λ) (q : ℕ) (x : T q) :
    enc R X q (First.termMap (A:=R) ((initialAction (R:=R) X a).restrictScalars k) (map_smul (initialAction (R:=R) X a)) q x) =
      X.i a * enc R X q x := by
  induction q with
  | zero =>
    change N R X at x
    rw [enc_zero]
    change X.i (a*x.val) = X.i a * X.i x.val
    exact map_mul _ _ _
  | succ q ih =>
    change T q ⊗[k] R at x
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero,mul_zero]
    | add x y hx hy => simp only [map_add,hx,hy,mul_add]
    | tmul x r =>
      rw [First.termMap,mapTerm_tmul,AlgHom.id_apply,enc_succ,enc_succ]
      have h := ih x
      unfold First.termMap at h
      rw [h]
      simp only [mul_assoc]

theorem encode_left (a : Λ) (n : ℕ) (x : W n) :
    encode R X n (leftOrdinary X a n x) = X.i a * encode R X n x := by
  cases n with
  | zero => exact map_mul X.i a x
  | succ q =>
    change B q at x
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero,mul_zero]
    | add x y hx hy => simp only [map_add,hx,hy,mul_add]
    | tmul x y =>
      change encode R X (q+1) ((First.termMap (A:=R)
        ((initialAction (R:=R) X a).restrictScalars k) (map_smul (initialAction (R:=R) X a)) q x) ⊗ₜ[k] y) = _
      rw [encode_succ,encode_succ,encode_first_prefix]
      simp only [mul_assoc]

variable (hc : Function.Bijective (scalar R X))

theorem product_left_eq (a : Λ) (n : ℕ) (x : W n) :
    reindex W (Nat.zero_add n) (product R X hc 0 n a x) = leftOrdinary X a n x := by
  apply (normal R X hc n).injective
  apply Subtype.ext
  rw [normal_val,normal_val]
  have r (m : ℕ) (e : m=n) (v : W m) : encode R X n (reindex W e v) = encode R X m v := by subst m; rfl
  rw [r, encode_product, encode_zero,encode_left]


#print axioms encode_first_prefix
#print axioms encode_left
#print axioms product_left_eq
end HigherReconstruction.PCTensor.Words

