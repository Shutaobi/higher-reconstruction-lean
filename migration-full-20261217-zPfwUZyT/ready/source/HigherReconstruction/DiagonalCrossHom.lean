import HigherReconstruction.HHBarCharGaugeAction

/-!
# Restricting a cocycle to paths with only the left endpoint twisted
The cochain F is the value on such paths, including the empty path of
object one. Its cocycle equation is the single-switch part of the usual
two-object Hochschild equation in suspended coordinates, degree zero.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct
variable {k A : Type*} [Field k] {g : A → ℤ} {p q n : ℤ}
set_option maxHeartbeats 800000

namespace Crossing
variable {D : RawDG k g} {W : Prism.Odd D} {E : StrictUnit D} {t : k}

def tail (D : RawDG k g) (F : Co k A) : Co k A :=
  last (D.mul.compl₁₂ ((θ g 1).comp F) LinearMap.id)

def hom (D : RawDG k g) (F : Co k A) : Co k A :=
  last (D.mul.compl₁₂ F (θ g 1))

theorem tail_last (F : Co k A) (v : V k A) (a : L k A) :
    tail D F (v * letter a) = D.mul (θ g 1 (F v)) a := by
  rw [tail,last_letter,LinearMap.compl₁₂_apply,LinearMap.comp_apply,LinearMap.id_apply]

theorem hom_last (F : Co k A) (v : V k A) (a : L k A) :
    hom D F (v * letter a) = D.mul (F v) (θ g 1 a) := by
  rw [hom,last_letter,LinearMap.compl₁₂_apply]

structure Single (W : Prism.Odd D) (t : k) (z : D.bar.cycles (-1)) where
  F : Co k A
  grade : ∀ {q} {v : V k A}, v ∈ Homogeneous k g q → Grade g (q-1) (F v)
  cocycle : ∀ a : L k A, ∀ v : V k A,
    D.d (F (letter a * v)) = F (D.b (letter a * v)) +
      D.mul a (symbol z v) - tail D F (letter a * v) -
      t • (D.mul W.x (F (letter a * v)) + F (left D W.x (letter a * v)))

namespace Single
variable {z : D.bar.cycles (-1)} (c : Single W t z)

theorem parity_F (v : V k A) : c.F (parity g v) = θ g 1 (c.F v) := by
  induction v using word_ind with
  | zero => simp
  | add u v i j => simp only [map_add,i,j]
  | smul r v i => simp only [map_smul,i]
  | basis w => rw [parity_word,map_smul,theta_grade 1 (c.grade (word_grade g w)),sub_add_cancel,one_mul]

theorem grade_hom {v : V k A} (hv : v ∈ Homogeneous k g q) :
    Grade g q (hom D c.F v) := by
  have h : letter (hom D c.F v) ∈ Homogeneous k g q := by
    change (letter.comp (hom D c.F)) v ∈ _
    apply map_mem_of_single
    intro j hj
    have e : degree g (FreeMonoid.toList j) = q := (Finsupp.mem_supported k _).mp hv hj
    change letter (hom D c.F (word (FreeMonoid.toList j))) ∈ _
    generalize FreeMonoid.toList j = w at *
    cases w using List.reverseRecOn with
    | nil => rw [word_nil,hom,last_one,map_zero]; exact Submodule.zero_mem _
    | append_singleton w i =>
      have r : word (k:=k) (w++[i]) = word w * letter (letter₀ k i) := by
        rw [letter₀,letter_single,one_smul,← word_append]
      rw [degree_append,show degree g [i] = g i by simp [degree]] at e
      rw [r,hom_last,show q=degree g w-1+g i+1 by omega]
      exact letter_grade (graded_mul D (c.grade (word_grade g w)) (theta_preserves 1 (atom_grade g i)))
  simpa only [cogenerator] using from_word h

theorem hom_tail (b : L k A) (v : V k A) :
    hom D c.F (right D b (parity g v)) = -D.mul (tail D c.F v) (θ g 1 b) := by
  induction v using by_last with
  | zero => simp
  | add u v i j => rw [map_add,map_add,map_add,i,j,map_add,map_add,LinearMap.add_apply,neg_add]
  | smul r v i => rw [map_smul,map_smul,map_smul,i,map_smul,map_smul,LinearMap.smul_apply,smul_neg]
  | empty => rw [parity_one,right_one,map_zero,tail,last_one,map_zero,LinearMap.zero_apply,neg_zero]
  | snoc w a =>
    rw [parity_last,map_neg,right_apply,map_neg,hom_last,c.parity_F,theta_mul,theta_twice,
      tail_last,D.assoc]

#print axioms parity_F
#print axioms grade_hom
#print axioms hom_tail
end Single
end Crossing
end HigherReconstruction.Characteristic.DiagonalBar
end
