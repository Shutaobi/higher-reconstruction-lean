import HigherReconstruction.PCVacuum
import HigherReconstruction.PCEncode

/-!
# All-degree normal form of the ordinary h-adjoined algebra

Decoding uses a representation into the opposite endomorphism ring,
and encoding uses multiplication in the actual universal quotient.
No normal form or freeness theorem about h-words is assumed.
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

theorem recover_prefix (q : ℕ) (x : T q) :
    snoc R X hc q (decode R X hc q (enc R X q x)) = x ⊗ₜ[k] eR R X := by
  induction q with
  | zero =>
    change N R X at x
    have hf : cut R X x.val = x := Subtype.ext (fixesL R X x)
    rw [enc_zero,decode_i,snoc_zero,hf]
  | succ q ih =>
    change T q ⊗[k] R at x
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero,TensorProduct.zero_tmul]
    | add _ _ ha hb => simp only [map_add,ha,hb,TensorProduct.add_tmul]
    | tmul x r =>
      have ht : terminal R X (scalar R X r).val (eR R X) = r • eR R X :=
        Subtype.ext (scalar R X r).property.2
      rw [enc_succ,decode_act,decode_h,ih,act_end,ht,snoc_end,get_scalar]

theorem decode_encode (n : ℕ) (x : W n) :
    decode R X hc n (encode R X n x) = x := by
  cases n with
  | zero => exact decode_i R X hc _
  | succ q =>
    change B q at x
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add _ _ ha hb => simp only [map_add,ha,hb]
    | tmul x y => rw [encode_succ,decode_act,decode_h,recover_prefix,act_end,terminal_eR]

omit [Algebra k R] [IsScalarTower k R Λ] in
theorem lastLetter (n : ℕ) (w : Word Λ (n+1)) :
    ∃ (u : Word Λ n) (a : Λ), X.word w = X.word u * X.hc * X.i a := by
  induction n with
  | zero =>
    cases w with
    | more a w =>
      cases w with
      | atom b => exact ⟨.atom a,b,rfl⟩
  | succ n ih =>
    cases w with
    | more a w =>
      obtain ⟨u,b,hu⟩ := ih w
      exact ⟨.more a u,b,by simp only [Data.word,hu,mul_assoc]⟩

theorem recover_word (n : ℕ) (w : Word Λ n) :
    encode R X n (decode R X hc n (X.word w)) = X.word w := by
  induction n with
  | zero =>
    cases w with
    | atom a => rw [Data.word,decode_i,encode_zero]
  | succ n ih =>
    obtain ⟨u,a,hu⟩ := lastLetter X n w
    rw [hu,decode_act,decode_h,encode_act,encode_h,ih]

theorem encode_decode (n : ℕ) (z : X.Q) (hz : z ∈ X.piece n) :
    encode R X n (decode R X hc n z) = z := by
  refine Submodule.span_induction (p := fun x _ => encode R X n (decode R X hc n x) = x)
    ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨w,rfl⟩
    exact recover_word R X hc n w
  · simp only [map_zero]
  · intro _ _ _ _ ha hb
    simp only [map_add,ha,hb]
  · intro _ _ _ ha
    simp only [map_smul,ha]

def normal (n : ℕ) : W n ≃ₗ[k] X.piece n where
  toFun x := ⟨encode R X n x,encode_piece R X n x⟩
  invFun z := decode R X hc n z.val
  left_inv x := decode_encode R X hc n x
  right_inv z := Subtype.ext (encode_decode R X hc n z.val z.property)
  map_add' x y := Subtype.ext (map_add (encode R X n) x y)
  map_smul' c x := Subtype.ext (map_smul (encode R X n) c x)

theorem normal_val (n : ℕ) (x : W n) : (normal R X hc n x).val = encode R X n x := rfl

theorem normal_symm (n : ℕ) (z : X.piece n) :
    (normal R X hc n).symm z = decode R X hc n z.val := rfl

theorem normal_h : (normal R X hc 1 (generator R X)).val = X.hc := by
  change X.i X.e * X.hc * X.i X.e = _
  rw [X.eh,X.he]

#print axioms recover_prefix
#print axioms decode_encode
#print axioms lastLetter
#print axioms recover_word
#print axioms encode_decode
#print axioms normal
#print axioms normal_h
end HigherReconstruction.PCTensor.Words
