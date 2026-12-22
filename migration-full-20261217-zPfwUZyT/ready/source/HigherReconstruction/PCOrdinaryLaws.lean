import HigherReconstruction.PCWordMultiply
import HigherReconstruction.PCWordDiff

/-!
# Graded algebra identities for the ordinary word coordinates

The degree is recorded by the number of h's; reindex is transport
only along an equality of those indices. The two edge rules avoid
postulating a term in weight −1.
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

variable (hc : Function.Bijective (scalar R X))

def reindex (V : ℕ → Type u) {n m : ℕ} (e : n = m) (x : V n) : V m := e ▸ x

theorem encode_reindex {n m : ℕ} (e : n = m) (x : W n) :
    encode R X m (reindex W e x) = encode R X n x := by
  cases e
  rfl

include hc in
theorem encode_injective (n : ℕ) : Function.Injective (encode R X n) :=
  (show Function.LeftInverse (decode R X hc n) (encode R X n) from decode_encode R X hc n).injective

local notation "P" => product R X hc
local notation "D₀" => ordinaryD R X

theorem add_product (n m : ℕ) (x y : W n) (z : W m) :
    P n m (x+y) z = P n m x z + P n m y z := by
  simp only [product_eq,map_add,add_mul]

theorem smul_product (n m : ℕ) (c : k) (x : W n) (z : W m) :
    P n m (c • x) z = c • P n m x z := by
  simp only [product_eq,map_smul,smul_mul_assoc]

theorem product_assoc (n m p : ℕ) (x : W n) (y : W m) (z : W p) :
    P (n+m) p (P n m x y) z =
      reindex W (Nat.add_assoc n m p).symm (P n (m+p) x (P m p y z)) := by
  apply encode_injective R X hc
  rw [encode_reindex,encode_product,encode_product,encode_product,encode_product,mul_assoc]

theorem one_product (n : ℕ) (x : W n) :
    reindex W (Nat.zero_add n) (P 0 n (1 : Λ) x) = x := by
  apply encode_injective R X hc
  rw [encode_reindex,encode_product,encode_zero,map_one,one_mul]

theorem product_one (n : ℕ) (x : W n) : P n 0 x (1 : Λ) = x := by
  rw [first_product,act_one]

theorem d_product_zero (n : ℕ) (x : W (n+1)) (a : Λ) :
    D₀ n (P (n+1) 0 x a) = P n 0 (D₀ n x) a := by
  apply encode_injective R X hc
  rw [first_product,first_product,← d_encode,encode_act,encode_act,
    X.leibniz,X.d_i,mul_zero,add_zero,d_encode]

theorem d_zero_product (m : ℕ) (a : Λ) (y : W (m+1)) :
    D₀ m (reindex W (Nat.zero_add (m+1)) (P 0 (m+1) a y)) =
      reindex W (Nat.zero_add m) (P 0 m a (D₀ m y)) := by
  apply encode_injective R X hc
  rw [← d_encode,encode_reindex,encode_reindex,encode_product,encode_product,
    X.graded_leibniz _ _ (encode_piece R X 0 a),encode_zero,X.d_i,zero_mul,zero_add,pow_zero,
    one_smul,d_encode]

theorem succ_index (n m : ℕ) : (n+1)+m = n+(m+1) := Nat.succ_add n m

theorem product_index (n m : ℕ) : (n+1)+(m+1) = n+(m+1)+1 := Nat.succ_add n (m+1)

theorem d_product (n m : ℕ) (x : W (n+1)) (y : W (m+1)) :
    D₀ (n+(m+1)) (reindex W (product_index n m) (P (n+1) (m+1) x y)) =
      P n (m+1) (D₀ n x) y +
      sign k (n+1) • reindex W (succ_index n m) (P (n+1) m x (D₀ m y)) := by
  apply encode_injective R X hc
  rw [← d_encode,encode_reindex,encode_product,
    X.graded_leibniz _ _ (encode_piece R X (n+1) x),d_encode,d_encode,
    map_add,map_smul,encode_reindex,encode_product,encode_product]
  rfl

#print axioms product_assoc
#print axioms one_product
#print axioms product_one
#print axioms d_product_zero
#print axioms d_zero_product
#print axioms d_product
end HigherReconstruction.PCTensor.Words
