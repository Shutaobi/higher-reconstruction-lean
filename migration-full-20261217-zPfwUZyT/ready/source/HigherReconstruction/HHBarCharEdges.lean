import HigherReconstruction.HHBarCharStrict

/-!
The two ends of the resolution will be actual suspended letters in a word.
These lemmas keep their linear decomposition independent of the algebra.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct
variable {k A : Type*} [Field k] {g : A → ℤ} {p q n : ℤ}
set_option maxHeartbeats 640000


abbrev letter₀ (k : Type*) [Field k] (a : A) := Finsupp.single a (1:k)
abbrev L (k A : Type*) [Field k] := Letters k A
abbrev V (k A : Type*) [Field k] := Words k A

theorem word_ind {P : V k A → Prop} (x : V k A)
    (zero : P 0) (add : ∀ u v, P u → P v → P (u+v))
    (smul : ∀ a : k, ∀ w : List A, P (word w) → P (a • word w))
    (basis : ∀ w : List A, P (word w)) : P x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => exact zero
  | add u v h j => exact add u v h j
  | single i r =>
    have e : MonoidAlgebra.single i r = r • word (FreeMonoid.toList i) := by
      rw [word,MonoidAlgebra.smul_single,smul_eq_mul,mul_one]
      rfl
    rw [e]
    exact smul _ _ (basis _)

theorem letter_ind {P : L k A → Prop} (x : L k A)
    (zero : P 0) (add : ∀ u v, P u → P v → P (u+v))
    (smul : ∀ a : k, ∀ i : A, P (letter₀ k i) → P (a • letter₀ k i))
    (basis : ∀ i : A, P (letter₀ k i)) : P x := by
  induction x using Finsupp.induction_linear with
  | zero => exact zero
  | add u v h j => exact add u v h j
  | single i r =>
    rw [show Finsupp.single i r = r • letter₀ k i by
      rw [letter₀,Finsupp.smul_single,smul_eq_mul,mul_one]]
    exact smul _ _ (basis _)

def onWord {Y : Type*} [AddCommMonoid Y] [Module k Y]
    (f : List A → Y) : V k A →ₗ[k] Y :=
  Finsupp.linearCombination k (fun i => f (FreeMonoid.toList i))

theorem on_word {Y : Type*} [AddCommMonoid Y] [Module k Y]
    (f : List A → Y) (w : List A) : onWord f (word (k:=k) w) = f w :=
  (Finsupp.linearCombination_single (v:=fun i => f (FreeMonoid.toList i)) k 1
    (FreeMonoid.ofList w)).trans (one_smul _ _)

def first {Y : Type*} [AddCommMonoid Y] [Module k Y]
    (f : L k A →ₗ[k] V k A →ₗ[k] Y) : V k A →ₗ[k] Y :=
  onWord (fun w => match w with | [] => 0 | i::t => f (letter₀ k i) (word t))

def last {Y : Type*} [AddCommMonoid Y] [Module k Y]
    (f : V k A →ₗ[k] L k A →ₗ[k] Y) : V k A →ₗ[k] Y :=
  onWord (fun w => match w.reverse with | [] => 0 | i::t => f (word t.reverse) (letter₀ k i))

section
variable {Y : Type*} [AddCommMonoid Y] [Module k Y]

@[simp] theorem first_one (f : L k A →ₗ[k] V k A →ₗ[k] Y) : first f 1 = 0 := by
  rw [first,← word_nil,on_word]

@[simp] theorem last_one (f : V k A →ₗ[k] L k A →ₗ[k] Y) : last f 1 = 0 := by
  rw [last,← word_nil,on_word]; rfl

theorem first_letter (f : L k A →ₗ[k] V k A →ₗ[k] Y) (a : L k A) (w : V k A) :
    first f (letter a * w) = f a w := by
  induction a using letter_ind with
  | zero => simp
  | add u v h j => rw [map_add,add_mul,map_add,h,j,map_add,LinearMap.add_apply]
  | smul r i h => rw [map_smul,smul_mul_assoc,map_smul,h,map_smul,LinearMap.smul_apply]
  | basis i =>
    rw [letter₀,letter_single,one_smul]
    induction w using word_ind with
    | zero => simp
    | add u v h j => rw [mul_add,map_add,h,j,map_add]
    | smul r i h => rw [mul_smul_comm,map_smul,h,map_smul]
    | basis v => rw [← word_append,first,on_word]; rfl

theorem last_letter (f : V k A →ₗ[k] L k A →ₗ[k] Y) (w : V k A) (a : L k A) :
    last f (w * letter a) = f w a := by
  induction a using letter_ind with
  | zero => simp
  | add u v h j => rw [map_add,mul_add,map_add,h,j,map_add]
  | smul r i h => rw [map_smul,mul_smul_comm,map_smul,h,map_smul]
  | basis i =>
    rw [letter₀,letter_single,one_smul]
    induction w using word_ind with
    | zero => simp
    | add u v h j => rw [add_mul,map_add,h,j,map_add,LinearMap.add_apply]
    | smul r i h => rw [smul_mul_assoc,map_smul,h,map_smul,LinearMap.smul_apply]
    | basis v =>
      rw [← word_append,last,on_word]
      simp only [List.reverse_append,List.reverse_singleton,List.singleton_append,List.reverse_reverse]

end

theorem on_cells {P : V k A → Prop} (x : V k A) (hx : x ∈ AtLeast k A 2)
    (zero : P 0) (add : ∀ u v, P u → P v → P (u+v))
    (smul : ∀ a : k, ∀ v, P v → P (a • v))
    (cell : ∀ (a : L k A) (w : V k A) (b : L k A), P (letter a * w * letter b)) :
    P x := by
  let U : Submodule k (V k A) := {
    carrier := {x | P x}
    zero_mem' := zero
    add_mem' := fun {x y} => add x y
    smul_mem' := smul }
  apply map_mem_of_single (V:=U) (LinearMap.id : Op k A) x
  intro i hi
  have hl : 2 ≤ (FreeMonoid.toList i).length := (Finsupp.mem_supported k _).mp hx hi
  change P (word (FreeMonoid.toList i))
  generalize FreeMonoid.toList i = w at *
  cases w with
  | nil => simp at hl
  | cons a w =>
    cases w using List.reverseRecOn with
    | nil => simp at hl
    | append_singleton w b =>
      have h := cell (letter₀ k a) (word w) (letter₀ k b)
      rw [letter₀,letter₀,letter_single,letter_single,one_smul,one_smul,
        ← word_append,← word_append] at h
      exact h

#print axioms on_cells
#print axioms first_letter
#print axioms last_letter
end HigherReconstruction.Characteristic.DiagonalBar
