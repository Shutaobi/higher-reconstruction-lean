import HigherReconstruction.DiagonalJointComparison
import HigherReconstruction.HHBarCharBiGrade

/-! # Strict DG maps and their tensor powers on actual words -/
noncomputable section
namespace HigherReconstruction.Characteristic
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open scoped TensorProduct
variable {k A B : Type*} [Field k] {g : A → ℤ} {h : B → ℤ} {p q r : ℤ}
variable {X : AlgebraBar k g} {Y : AlgebraBar k h}
open DiagonalBar
open BarArrow
variable {D : RawDG k g} {E : RawDG k h} {n : ℕ}

structure StrictDG (D : RawDG k g) (E : RawDG k h) where
  f : L k A →ₗ[k] L k B
  grade : ∀ {i : ℤ} {x}, Grade g i x → Grade h i (f x)
  chain : ∀ x, E.d (f x) = f (D.d x)
  product : ∀ x y, E.mul (f x) (f y) = f (D.mul x y)

namespace StrictDG
variable (f : StrictDG D E)

theorem cons (i : A) (w : List A) : word (k:=k) (i::w) = letter (letter₀ k i) * word w := by
  rw [letter₀,letter_single,one_smul,← word_append]
  rfl

theorem graded_power (l : L k A →ₗ[k] L k B)
    (d : ∀ {i : ℤ} {x}, Grade g i x → Grade h i (l x)) :
    Graded₀ g h (diagonal l).toLinearMap := by
  have e : ∀ w, diagonal l (word w) ∈ Homogeneous k h (degree g w) := by
    intro w
    induction w with
    | nil => simpa only [word_nil,map_one,degree] using word_grade (k:=k) h []
    | cons i w ih =>
      rw [cons,map_mul,diagonal_letter,degree]
      exact grade_mul (letter_grade (d (atom_grade g i))) ih
  intro i x hx
  apply map_mem_of_single
  intro w hw
  have u : degree g (FreeMonoid.toList w) = i := (Finsupp.mem_supported k x).mp hx hw
  rw [← u]
  exact e _

theorem power_letters (l : L k A →ₗ[k] L k B) : letterMap (diagonal l).toLinearMap := by
  intro x
  have hx : corestrict (diagonal l x) = l (corestrict x) :=
    LinearMap.congr_fun (corestrict_diagonal l) x
  change letter (corestrict (diagonal l x)) = diagonal l _
  rw [hx,diagonal_letter]

theorem power_coal (l : L k A →ₗ[k] L k B) : BarMarked.Coal (diagonal l).toLinearMap := by
  apply ext_word
  intro w
  simp only [LinearMap.comp_apply,AlgHom.toLinearMap_apply,diagonal_word,deconcat_word,
    map_list_sum,List.map_map,Function.comp_def,TensorProduct.map_tmul]
  exact deconcat_product (fun i => l (letter₀ k i)) w

theorem theta (x : L k A) : θ h 1 (f.f x) = f.f (θ g 1 x) := by
  induction x using letter_ind with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | smul c i ih => simp only [map_smul,ih]
  | basis i => rw [theta_grade _ (f.grade (atom_grade g i)),theta_grade _ (atom_grade g i),map_smul]

theorem left_natural (x : L k A) (w : V k A) :
    left E (f.f x) (diagonal f.f w) = diagonal f.f (left D x w) := by
  induction w using by_first with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | smul c i ih => simp only [map_smul,ih]
  | empty => simp
  | cons a w => rw [map_mul,diagonal_letter,left_apply,left_apply,f.product,map_mul,diagonal_letter]

theorem natural (w : V k A) :
    E.b (diagonal f.f w) = diagonal f.f (D.b w) := by
  induction w using word_ind with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | smul c i ih => simp only [map_smul,ih]
  | basis w =>
    induction w with
    | nil => rw [word_nil,map_one,D.b_zero,E.b_zero,map_zero]
    | cons i w ih =>
      rw [cons,map_mul,diagonal_letter,b_first,f.chain,f.theta,f.left_natural,ih,b_first]
      simp only [map_sub,map_mul,map_neg,diagonal_letter]

def arrow : BarArrow D.bar E.bar where
  f := (diagonal f.f).toLinearMap
  unit := map_one (diagonal f.f)
  chain := f.natural
  prim {p x} hx := by
    refine ⟨graded_power f.f f.grade hx.1,?_⟩
    obtain ⟨y,rfl⟩ := hx.2
    exact ⟨f.f y,(diagonal_letter f.f y).symm⟩

#print axioms power_coal
#print axioms natural
#print axioms arrow
end StrictDG
end HigherReconstruction.Characteristic
end
