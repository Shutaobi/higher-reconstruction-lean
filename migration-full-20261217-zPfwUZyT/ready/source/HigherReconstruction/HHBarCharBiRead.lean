import HigherReconstruction.HHBarCharBiCup
import HigherReconstruction.HHBarCharBiGrade

/-!
A cochain on the middle factors induces a graded map of the bar
bimodule by multiplying the unsuspended ends. The θ on the left is
the degree of the tested cochain; the θ on the right undoes suspension.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct
variable {k A : Type*} [Field k] {g : A → ℤ} {p q n : ℤ}
set_option maxHeartbeats 640000


variable (D : RawDG k g)

def evaluate (n : ℤ) (f : Co k A) : Co k A :=
  first (D.mul.compl₁₂ (θ g n) (last (D.mul.compl₁₂ f (θ g 1))))

theorem eval_cell (n : ℤ) (f : Co k A) (a b : L k A) (w : V k A) :
    evaluate D n f (letter a * w * letter b) =
      D.mul (θ g n a) (D.mul (f w) (θ g 1 b)) := by
  rw [mul_assoc,evaluate,first_letter,LinearMap.compl₁₂_apply,last_letter,LinearMap.compl₁₂_apply]

def Compatible (n : ℤ) (F : Co k A) : Prop :=
  ∀ (x : L k A) (w : V k A), w ∈ AtLeast k A 2 →
    F (left D x w) = D.mul (θ g n x) (F w) ∧ F (right D (θ g 1 x) w) = D.mul (F w) x

theorem eval_compatible (n : ℤ) (f : Co k A) : Compatible D n (evaluate D n f) := by
  intro x w hw
  refine on_cells (P:=fun v => evaluate D n f (left D x v) =
      D.mul (θ g n x) (evaluate D n f v) ∧ evaluate D n f (right D (θ g 1 x) v) =
      D.mul (evaluate D n f v) x) w hw ?_ ?_ ?_ ?_
  · simp
  · intro u v h j
    simp only [map_add,h.1,h.2,j.1,j.2,LinearMap.add_apply,and_self]
  · intro r v h
    simp only [map_smul,h.1,h.2,LinearMap.smul_apply,and_self]
  · intro a w b
    rw [mul_assoc,left_apply,← mul_assoc,← mul_assoc,right_apply,
      eval_cell,eval_cell,eval_cell,theta_mul,theta_mul,theta_twice]
    simp only [D.assoc,and_self]

theorem aug_compatible : Compatible D 0 (aug D) := by
  intro x w hw
  refine on_cells (P:=fun v => aug D (left D x v) =
      D.mul (θ g 0 x) (aug D v) ∧ aug D (right D (θ g 1 x) v) =
      D.mul (aug D v) x) w hw ?_ ?_ ?_ ?_
  · simp
  · intro u v h j
    simp only [map_add,h.1,h.2,j.1,j.2,LinearMap.add_apply,and_self]
  · intro r v h
    simp only [map_smul,h.1,h.2,LinearMap.smul_apply,and_self]
  · intro a w b
    rw [mul_assoc,left_apply,← mul_assoc,← mul_assoc,right_apply,
      aug_cell,aug_cell,aug_cell,theta_zero,theta_mul,theta_twice]
    simp only [map_smul,LinearMap.smul_apply,D.assoc,and_self]

theorem eval_head (n : ℤ) (f : Co k A) (a b : L k A) (w : V k A) :
    evaluate D n f (left D a w * letter b) =
      D.mul (θ g n a) (D.mul (conv D ((θ g n).comp corestrict) f w) (θ g 1 b)) := by
  induction w using by_first with
  | zero => simp
  | add u v h j => simp only [map_add,add_mul,h,j,LinearMap.add_apply]
  | smul r i h => simp only [map_smul,smul_mul_assoc,h,LinearMap.smul_apply]
  | empty => rw [left_one,zero_mul,map_zero,conv_one,LinearMap.comp_apply,core_one];simp
  | cons x w =>
    rw [left_apply,eval_cell,theta_mul,conv_first,D.assoc,D.assoc]

theorem eval_grade (n : ℤ) (f : Co k A)
    (hf : ∀ {p} {v : V k A}, v ∈ Homogeneous k g p → Grade g (p+n-1) (f v))
    {v : V k A} (hv : v ∈ piece k g q) :
    Grade g (n+q-1) (evaluate D n f v) := by
  have h : letter (evaluate D n f v) ∈ Homogeneous k g (n+q-1) := by
    change (letter.comp (evaluate D n f)) v ∈ _
    apply map_mem_of_single
    intro i hi
    have hh : degree g (FreeMonoid.toList i) = q-2 := (Finsupp.mem_supported k _).mp hv.2 hi
    have l : 2 ≤ (FreeMonoid.toList i).length := (Finsupp.mem_supported k _).mp hv.1 hi
    change letter (evaluate D n f (word (FreeMonoid.toList i))) ∈ _
    generalize FreeMonoid.toList i = w at *
    cases w with
    | nil => simp at l
    | cons a w =>
      cases w using List.reverseRecOn with
      | nil => simp at l
      | append_singleton w b =>
        have e : word (k:=k) (a::(w++[b])) =
            letter (letter₀ k a)*word w*letter (letter₀ k b) := by
          rw [letter₀,letter₀,letter_single,letter_single,one_smul,one_smul,
            ← word_append,← word_append];rfl
        rw [show a::(w++[b]) = [a]++(w++[b]) by rfl,degree_append,degree_append,
          show degree g [a] = g a by simp [degree],show degree g [b] = g b by simp [degree]] at hh
        rw [e,eval_cell,show n+q-1=g a+(degree g w+n-1+g b+1)+1 by omega]
        exact letter_grade (graded_mul D (theta_preserves n (atom_grade g a))
          (graded_mul D (hf (word_grade g w)) (theta_preserves 1 (atom_grade g b))))
  have e := from_word h
  rwa [cogenerator] at e

#print axioms eval_cell
#print axioms eval_compatible
#print axioms aug_compatible
#print axioms eval_head
end HigherReconstruction.Characteristic.DiagonalBar
