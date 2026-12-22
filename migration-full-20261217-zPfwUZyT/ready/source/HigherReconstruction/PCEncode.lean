import HigherReconstruction.PCSnoc

/-!
# Reading pure tensors as words in Λ⟨h⟩/(eh = he = h)

Both the weight and the corner action are proved in the quotient.
In particular there is no use of a presentation by a direct sum of
tensors as an axiom.
-/
noncomputable section
namespace HigherReconstruction.PCTensor.Words
open HigherReconstruction.HAdjoin
open HigherReconstruction.CompletedBarUnitInsertion
open HigherReconstruction.CompletedBarUnitLimit
open HigherReconstruction.CompletedBarAdicTower
open HigherReconstruction.CompletedBarAdicProducts
open HigherReconstruction.CompletedBarBirthLimit
open HigherReconstruction.PCTensor.Bar
open HigherReconstruction.PCTensor.Faces
open HigherReconstruction.CompletedBarAugmentedCone
open HigherReconstruction.CompletedBarFlatComplex
open HigherReconstruction.CompletedBarFiniteAdic
open scoped TensorProduct
universe u
variable {k : Type u} [Field k] (R : Type u) {Λ : Type u}
  [CommRing R] [Algebra k R] [Ring Λ] [Algebra k Λ] [Algebra R Λ] [IsScalarTower k R Λ]
  (X : Data k Λ)

local notation "T" => Term k R (N R X)
local notation "B" => Two k R (N R X) (M R X)
local notation "W" => Append.Term Λ B

def middle : R →ₗ[k] X.Q :=
  X.i.toLinearMap.comp (((corner R X).subtype.comp (scalar R X)).restrictScalars k)

def writeH {A B' : Type u} [AddCommGroup A] [Module k A]
    [AddCommGroup B'] [Module k B'] (f : A →ₗ[k] X.Q) (g : B' →ₗ[k] X.Q) :
    A ⊗[k] B' →ₗ[k] X.Q :=
  TensorProduct.lift ((LinearMap.mul k X.Q).compl₁₂
    (((LinearMap.mul k X.Q).flip X.hc).comp f) g)

def enc : ∀ q, T q →ₗ[k] X.Q
  | 0 => X.i.toLinearMap.comp ((left R X).subtype.restrictScalars k)
  | q+1 => writeH X (enc q) (middle R X)

def encode : ∀ n, W n →ₗ[k] X.Q
  | 0 => X.i.toLinearMap
  | q+1 => writeH X (enc R X q) (X.i.toLinearMap.comp ((right R X).subtype.restrictScalars k))

theorem enc_zero (x : N R X) : enc R X 0 x = X.i x.val := rfl

theorem enc_succ (q : ℕ) (x : T q) (r : R) :
    enc R X (q+1) (x ⊗ₜ[k] r) = enc R X q x * X.hc * X.i (scalar R X r).val := rfl

theorem encode_zero (a : Λ) : encode R X 0 a = X.i a := rfl

theorem encode_succ (q : ℕ) (x : T q) (y : M R X) :
    encode R X (q+1) (x ⊗ₜ[k] y) = enc R X q x * X.hc * X.i y.val := rfl

section Quotient
omit [IsScalarTower k R Λ] [Algebra k R] in
theorem add_h {q : ℕ} {z : X.Q} (hz : z ∈ X.piece q) (a : Λ) :
    z * X.hc * X.i a ∈ X.piece (q+1) := by
  simpa only [Nat.zero_add,Nat.one_add] using X.piece_mul (X.piece_mul hz X.h_mem) (X.i_mem a)
end Quotient

theorem enc_piece (q : ℕ) (x : T q) : enc R X q x ∈ X.piece q := by
  induction q with
  | zero => exact X.i_mem _
  | succ q ih =>
    change T q ⊗[k] R at x
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact (X.piece _).zero_mem
    | add _ _ ha hb => rw [map_add]; exact (X.piece _).add_mem ha hb
    | tmul x r => exact add_h X (ih x) _

theorem encode_piece (q : ℕ) (x : W q) : encode R X q x ∈ X.piece q := by
  cases q with
  | zero => exact X.i_mem _
  | succ q =>
    change B q at x
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact (X.piece _).zero_mem
    | add _ _ ha hb => rw [map_add]; exact (X.piece _).add_mem ha hb
    | tmul x y => exact add_h X (enc_piece R X q x) _

theorem enc_fix (q : ℕ) (x : T q) : enc R X q x * X.i X.e = enc R X q x := by
  cases q with
  | zero => rw [enc_zero,← map_mul,fixesL]
  | succ q =>
    change T q ⊗[k] R at x
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero,zero_mul]
    | add _ _ ha hb => simp only [map_add,add_mul,ha,hb]
    | tmul x r =>
      have he : (scalar R X r).val * X.e = (scalar R X r).val := (scalar R X r).property.1
      rw [enc_succ,mul_assoc _ (X.i _) _,← map_mul,he]

theorem enc_act (q : ℕ) (x : T q) (r : R) :
    enc R X q (rightAct k R (N R X) q x r) = enc R X q x * X.i (scalar R X r).val := by
  cases q with
  | zero =>
    change N R X at x
    rw [rightAct_zero,enc_zero,enc_zero,← map_mul,right_scalar]
    rfl
  | succ q =>
    change T q ⊗[k] R at x
    induction x using TensorProduct.induction_on with
    | zero => simp only [rightAct_zero_arg,map_zero,zero_mul]
    | add a b ha hb => rw [rightAct_add k R (N R X) (q+1) a b r,map_add,map_add,add_mul,ha,hb]
    | tmul x a =>
      rw [rightAct_succ,enc_succ,enc_succ,scalar_mul,map_mul,mul_assoc _ (X.i _) _]

theorem encode_act (n : ℕ) (z : W n) (a : Λ) :
    encode R X n (act R X a n z) = encode R X n z * X.i a := by
  cases n with
  | zero => exact map_mul X.i _ _
  | succ q =>
    change B q at z
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero,zero_mul]
    | add _ _ ha hb => simp only [map_add,add_mul,ha,hb]
    | tmul x y =>
      rw [act_end,encode_succ,encode_succ,mul_assoc _ (X.i _) _,← map_mul]
      rfl

theorem encode_h (hc : Function.Bijective (scalar R X)) (n : ℕ) (z : W n) :
    encode R X (n+1) (snoc R X hc n z) = encode R X n z * X.hc := by
  cases n with
  | zero =>
    change Λ at z
    change X.i (z * X.e) * X.hc * X.i X.e = X.i z * X.hc
    rw [map_mul,mul_assoc _ (X.i X.e) _,X.eh,mul_assoc,X.he]
  | succ q =>
    change B q at z
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero,zero_mul]
    | add _ _ ha hb => simp only [map_add,add_mul,ha,hb]
    | tmul x y =>
      rw [snoc_end,encode_succ,enc_succ,encode_succ,get_val,map_mul]
      change _ * X.hc * X.i X.e = _
      rw [mul_assoc _ X.hc (X.i X.e),X.he,mul_assoc _ (X.i _ * X.i X.e) _,
        mul_assoc (X.i _) (X.i X.e) _,X.eh,mul_assoc _ (X.i y.val) _]

#print axioms enc_piece
#print axioms encode_piece
#print axioms enc_fix
#print axioms enc_act
#print axioms encode_act
#print axioms encode_h
end HigherReconstruction.PCTensor.Words
