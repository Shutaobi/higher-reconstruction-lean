import HigherReconstruction.PCEncode

/-!
# Signed two-sided bar faces are the h-replacement differential

The Leibniz rule is used in HAdjoin.Q itself. The sign of the right
action on M is (−1)^(q+1), not (−1)^q. In weight 1 the map is the
ordinary multiplication with target Λ.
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

theorem derivative (q : ℕ) (x : T q) (a : Λ) :
    X.d (enc R X q x * X.hc * X.i a) =
      X.d (enc R X q x) * X.hc * X.i a + sign k q • (enc R X q x * X.i a) := by
  rw [X.leibniz _ (X.i a),X.d_i,mul_zero,add_zero,
    X.graded_leibniz _ _ (enc_piece R X q x),X.d_h,enc_fix,add_mul,smul_mul_assoc]
  rfl

theorem d_enc (q : ℕ) (x : T (q+1)) :
    X.d (enc R X (q+1) x) = enc R X q (D k R (N R X) q x) := by
  induction q with
  | zero =>
    change T 0 ⊗[k] R at x
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add _ _ ha hb => simp only [map_add,ha,hb]
    | tmul u r =>
      rw [enc_succ,derivative,sign_zero,one_smul,enc_zero,X.d_i,zero_mul,zero_mul,zero_add]
      exact (enc_act R X 0 u r).symm
  | succ q ih =>
    change T (q+1) ⊗[k] R at x
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add _ _ ha hb => simp only [map_add,ha,hb]
    | tmul u r =>
      rw [enc_succ,derivative,ih,D_succ,map_add,map_smul,enc_act,enc_succ]

abbrev ordinaryD :=
  Append.differential (diff k R (N R X) (M R X)) (Pairing.linear k (pairing R X))

theorem d_first (z : B 0) :
    X.d (encode R X 1 z) = encode R X 0 (ordinaryD R X 0 z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add _ _ ha hb => simp only [map_add,ha,hb]
  | tmul x y =>
    rw [encode_succ,derivative,sign_zero,one_smul,enc_zero,X.d_i,zero_mul,zero_mul,zero_add,← map_mul]
    rfl

theorem d_two (q : ℕ) (z : B (q+1)) :
    X.d (encode R X (q+2) z) = encode R X (q+1) (diff k R (N R X) (M R X) q z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add _ _ ha hb => simp only [map_add,ha,hb]
  | tmul u y =>
    change T q ⊗[k] R at u
    induction u using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.zero_tmul,map_zero]
    | add _ _ ha hb => simp only [TensorProduct.add_tmul,map_add,ha,hb]
    | tmul x r =>
      rw [encode_succ,derivative,d_enc,diff_tmul,map_add,map_smul,encode_succ,encode_succ,enc_succ,
        mul_assoc _ (X.i (scalar R X r).val) _,← map_mul,left_scalar]
      rfl

theorem d_encode (n : ℕ) (x : W (n+1)) :
    X.d (encode R X (n+1) x) = encode R X n (ordinaryD R X n x) := by
  cases n with
  | zero => exact d_first R X x
  | succ q => exact d_two R X q x

#print axioms derivative
#print axioms d_enc
#print axioms d_first
#print axioms d_two
#print axioms d_encode
end HigherReconstruction.PCTensor.Words
