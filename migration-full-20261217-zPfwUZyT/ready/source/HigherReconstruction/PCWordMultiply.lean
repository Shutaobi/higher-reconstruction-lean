import HigherReconstruction.PCJetWord
import HigherReconstruction.PCWordIso

/-!
# Concatenation of h-words descends to every simultaneous jet

The proof establishes ordinary multiplication in the universal algebra,
then descends the result on BOTH entries. In particular a choice of lifts
at a finite level cannot change a computed product.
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

variable (I : Ideal R) (j : ℕ)
local notation "mL" => moduleMk k R Λ I j
local notation "mN" => moduleMk k R (N R X) I j
local notation "mM" => moduleMk k R (M R X) I j
local notation "pT" => mapTerm (quotientArrow k R (N R X) I j)

variable (hc : Function.Bijective (scalar R X))

def prefixProduct (n q : ℕ) (x : W n) : T q →ₗ[k] W (n+q) :=
  (decode R X hc (n+q)).comp (((LinearMap.mul k X.Q) (encode R X n x)).comp (enc R X q))

def product (n m : ℕ) (x : W n) : W m →ₗ[k] W (n+m) :=
  (decode R X hc (n+m)).comp (((LinearMap.mul k X.Q) (encode R X n x)).comp (encode R X m))

theorem product_eq (n m : ℕ) (x : W n) (y : W m) :
    product R X hc n m x y = decode R X hc (n+m) (encode R X n x * encode R X m y) := rfl

theorem encode_product (n m : ℕ) (x : W n) (y : W m) :
    encode R X (n+m) (product R X hc n m x y) = encode R X n x * encode R X m y := by
  rw [product_eq]
  apply encode_decode
  rw [Nat.add_comm]
  exact X.piece_mul (encode_piece R X n x) (encode_piece R X m y)

theorem first_prefix (n : ℕ) (x : W n) (y : N R X) :
    prefixProduct R X hc n 0 x y = act R X y.val n x := by
  change decode R X hc n (encode R X n x * X.i y.val) = _
  rw [decode_act,decode_encode]

theorem next_prefix (n q : ℕ) (x : W n) (u : T q) (r : R) :
    prefixProduct R X hc n (q+1) x (u ⊗ₜ[k] r) =
      act R X (scalar R X r).val (n+q+1) (snoc R X hc (n+q) (prefixProduct R X hc n q x u)) := by
  change decode R X hc (n+q+1) (encode R X n x * enc R X (q+1) (u ⊗ₜ[k] r)) = _
  rw [enc_succ,← mul_assoc,← mul_assoc,decode_act,decode_h]
  rfl

theorem first_product (n : ℕ) (x : W n) (a : Λ) :
    product R X hc n 0 x a = act R X a n x := by
  change decode R X hc n (encode R X n x * X.i a) = _
  rw [decode_act,decode_encode]

theorem next_product (n q : ℕ) (x : W n) (u : T q) (y : M R X) :
    product R X hc n (q+1) x (u ⊗ₜ[k] y) =
      act R X y.val (n+q+1) (snoc R X hc (n+q) (prefixProduct R X hc n q x u)) := by
  change decode R X hc (n+q+1) (encode R X n x * encode R X (q+1) (u ⊗ₜ[k] y)) = _
  rw [encode_succ,← mul_assoc,← mul_assoc,decode_act,decode_h]
  rfl

theorem prefix_congr (n q : ℕ) {x x' : W n} (hx : reduce R X I j n x = reduce R X I j n x')
    {y y' : T q} (hy : pT q y = pT q y') :
    reduce R X I j (n+q) (prefixProduct R X hc n q x y) =
      reduce R X I j (n+q) (prefixProduct R X hc n q x' y') := by
  induction q with
  | zero =>
    change N R X at y y'
    have h : mL y.val = mL y'.val := quotient_congr k I j (left R X).subtype hy
    rw [first_prefix,first_prefix]
    exact act_congr R X I j n hx h
  | succ q ih =>
    refine tensor_congr (reduction_surj k R (N R X) I q j)
      (p:=pT q) (q:=(ringMk k R I j).toLinearMap) (ringMk_surj k R I j)
      ((reduce R X I j (n+(q+1))).comp (prefixProduct R X hc n (q+1) x))
      ((reduce R X I j (n+(q+1))).comp (prefixProduct R X hc n (q+1) x')) ?_ hy
    intro u u' r r' hu hr
    have he : mL (scalar R X r).val = mL (scalar R X r').val := by
      rw [scalar_val,scalar_val,mk_action,mk_action]
      exact congrArg (fun a : RingQuot R I j => a • mL X.e) hr
    rw [LinearMap.comp_apply,LinearMap.comp_apply,next_prefix,next_prefix]
    exact act_congr R X I j (n+q+1) (snoc_congr R X I j hc (n+q) (ih hu)) he

theorem product_congr (n m : ℕ) {x x' : W n} (hx : reduce R X I j n x = reduce R X I j n x')
    {y y' : W m} (hy : reduce R X I j m y = reduce R X I j m y') :
    reduce R X I j (n+m) (product R X hc n m x y) =
      reduce R X I j (n+m) (product R X hc n m x' y') := by
  cases m with
  | zero =>
    rw [first_product,first_product]
    exact act_congr R X I j n hx hy
  | succ q =>
    refine tensor_congr (reduction_surj k R (N R X) I q j) (moduleMk_surj k R (M R X) I j)
      ((reduce R X I j (n+(q+1))).comp (product R X hc n (q+1) x))
      ((reduce R X I j (n+(q+1))).comp (product R X hc n (q+1) x')) ?_ hy
    intro u u' v v' hu hv
    have he : mL v.val = mL v'.val := quotient_congr k I j (right R X).subtype hv
    exact (congrArg (reduce R X I j (n+q+1)) (next_product R X hc n q x u v)).trans
      ((act_congr R X I j (n+q+1)
        (snoc_congr R X I j hc (n+q) (prefix_congr R X I j hc n q hx hu)) he).trans
          (congrArg (reduce R X I j (n+q+1)) (next_product R X hc n q x' u' v')).symm)

#print axioms encode_product
#print axioms next_product
#print axioms prefix_congr
#print axioms product_congr
end HigherReconstruction.PCTensor.Words
