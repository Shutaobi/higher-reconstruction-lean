import HigherReconstruction.HHBarCharCochain

/-!
# §2.3: strict zero-ary cochains really are coderivations

An arity-zero coefficient inserts one letter in each of the n+1 gaps.
The recursion below checks the tensor coproduct identity directly,
including the empty word and the Koszul sign after a prefix.
-/
noncomputable section
namespace HigherReconstruction.Characteristic
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct

variable {k A : Type*} [Field k] {g : A → ℤ} {p q r : ℤ}

variable (g : A → ℤ) (p : ℤ) (x : Letters k A)

def slot : List A → Words k A
  | [] => letter x
  | a :: w => letter x * word (a::w) + koszulSign k (p*g a) • (word [a] * slot w)

def put : Op k A :=
  Finsupp.linearCombination k fun i => slot g p x (FreeMonoid.toList i)

theorem put_word (w : List A) : put g p x (word w) = slot g p x w := by
  let f : FreeMonoid A → Words k A := fun i => slot g p x (FreeMonoid.toList i)
  exact (Finsupp.linearCombination_single (v:=f) k 1 (FreeMonoid.ofList w)).trans (one_smul _ _)

theorem put_one : put g p x 1 = letter x := by rw [← word_nil,put_word,slot]

theorem put_cons (a : A) (w : List A) : put g p x (word (a::w)) =
    letter x * word (a::w) + koszulSign k (p*g a) • (word [a] * put g p x (word w)) := by
  rw [put_word,put_word,slot]

theorem put_prepend (a : A) (v : Words k A) : put g p x (word [a] * v) =
    letter x * (word [a] * v) + koszulSign k (p*g a) • (word [a] * put g p x v) := by
  have e : (put g p x).comp (LinearMap.mul k _ (word [a])) =
      (LinearMap.mul k _ (letter x)).comp (LinearMap.mul k _ (word [a])) +
      koszulSign k (p*g a) • (LinearMap.mul k _ (word [a])).comp (put g p x) := by
    apply ext_word
    intro w
    simp only [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.smul_apply,
      LinearMap.mul_apply',← word_append]
    exact put_cons g p x a w
  exact LinearMap.congr_fun e v

theorem sign_prepend (a : A) (v : Words k A) : signOp g p (word [a] * v) =
    koszulSign k (p*g a) • (word [a] * signOp g p v) := by
  have e : (signOp g p).comp (LinearMap.mul k (Words k A) (word [a])) =
      koszulSign k (p*g a) • (LinearMap.mul k _ (word [a])).comp (signOp g p) := by
    apply ext_word
    intro w
    simp only [LinearMap.comp_apply,LinearMap.smul_apply,LinearMap.mul_apply',
      ← word_append,signOp_word,degree_append,mul_add,koszulSign_add,mul_smul_comm,smul_smul]
    rw [show degree g [a] = g a by simp [degree]]
  exact LinearMap.congr_fun e v

abbrev front (y : Words k A) : Biwords k A →ₗ[k] Biwords k A :=
  TensorProduct.map (LinearMap.mul k _ y) LinearMap.id

theorem twice_prepend (a : A) (t : Biwords k A) :
    twice g p (put g p x) (front (word [a]) t) =
      front (letter x) (front (word [a]) t) +
      koszulSign k (p*g a) • front (word [a]) (twice g p (put g p x) t) := by
  have e : (twice g p (put g p x)).comp (front (word [a])) =
      (front (letter x)).comp (front (word [a])) +
      koszulSign k (p*g a) • (front (word [a])).comp (twice g p (put g p x)) := by
    apply TensorProduct.ext'
    intro y z
    simp only [twice,front,LinearMap.comp_apply,LinearMap.add_apply,LinearMap.smul_apply,
      TensorProduct.map_tmul,LinearMap.id_apply,LinearMap.mul_apply',put_prepend,sign_prepend,
      TensorProduct.add_tmul,TensorProduct.smul_tmul',map_add,smul_add]
    abel
  exact LinearMap.congr_fun e t

theorem put_relative : Relative LinearMap.id (signOp g p) (put g p x) := by
  change deconcat.comp (put g p x) = (twice g p _).comp deconcat
  apply ext_word
  intro w
  change deconcat (put g p x (word w)) = twice g p (put g p x) (deconcat (word w))
  induction w with
  | nil =>
    rw [word_nil,put_one,deconcat_letter,deconcat_one,twice,LinearMap.add_apply,
      TensorProduct.map_tmul,TensorProduct.map_tmul,LinearMap.id_apply,put_one,signOp_one,add_comm]
  | cons a w h =>
    have eq : word (k:=k) (a::w) = word [a] * word w := word_append [a] w
    rw [eq,put_prepend,map_add,map_smul,deconcat_letter_mul,deconcat_cons,deconcat_cons,h,
      map_add,map_add,twice_prepend]
    simp only [twice,front,LinearMap.add_apply,TensorProduct.map_tmul,LinearMap.id_apply,
      LinearMap.mul_apply',put_one,signOp_one,mul_one,put_prepend,TensorProduct.tmul_add,
      TensorProduct.tmul_smul,smul_add]
    abel

theorem put_form (hx : letter x ∈ Homogeneous k g p) : Form g p (put g p x) := by
  refine ⟨?_,put_relative g p x⟩
  intro w
  induction w with
  | nil => rw [word_nil,put_one,show degree g []+p=p by simp [degree]]; exact hx
  | cons a w h =>
    rw [put_cons]
    apply Submodule.add_mem
    · rw [add_comm]; exact grade_mul hx (word_grade g (a::w))
    · apply Submodule.smul_mem
      rw [show degree g (a::w)+p=degree g [a]+(degree g w+p) by simp [degree,add_assoc]]
      exact grade_mul (word_grade g [a]) h

#print axioms put_relative
#print axioms put_form
end HigherReconstruction.Characteristic
