import HigherReconstruction.DiagonalStrictTensor

/-! # Filtration, degree, and the exact unary homotopy identity -/
noncomputable section
namespace HigherReconstruction.Characteristic
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open scoped TensorProduct
variable {k A B : Type*} [Field k] {g : A → ℤ} {h : B → ℤ} {p q r : ℤ}
variable {X : AlgebraBar k g} {Y : AlgebraBar k h}
open DiagonalBar
open BarArrow
variable {D : RawDG k g} {E : RawDG k h} {n : ℕ}
namespace StrictDG
variable (f : StrictDG D E)
namespace Splitting
variable {f : StrictDG D E} (S : Splitting f)

theorem filtered : Filtered S.H := by
  apply filtered_of_words
  intro w
  induction w with
  | nil => rw [word_nil,S.empty];exact Submodule.zero_mem _
  | cons i w ih =>
    rw [cons,S.head,List.length_cons]
    exact Submodule.sub_mem _ (cons_short _ (word_short w (by omega))) (cons_short _ ih)

theorem shift : Arity.Shift h h (-1) S.H := by
  have e : ∀ w, S.H (word w) ∈ Homogeneous k h (degree h w + (-1)) := by
    intro w
    induction w with
    | nil => rw [word_nil,S.empty];exact Submodule.zero_mem _
    | cons i w ih =>
      rw [cons,S.head,show degree h (i::w)=h i+degree h w by simp [degree]]
      apply Submodule.sub_mem
      · rw [show h i + degree h w + (-1) = h i - 1 + degree h w by omega]
        exact grade_mul (letter_grade (S.gradeK (atom_grade h i))) (word_grade h w)
      · rw [add_assoc]
        exact grade_mul (letter_grade (S.gradeQ (theta_preserves _ (atom_grade h i)))) ih
  intro i x hx
  apply map_mem_of_single
  intro w hw
  have u : degree h (FreeMonoid.toList w) = i := (Finsupp.mem_supported k x).mp hx hw
  rw [← u]
  exact e _

theorem letterH : letterMap S.H := by
  intro x
  rw [S.core,S.only]

theorem unary (x : V k B) (hx : letter (corestrict x) = x) :
    E.b (S.H x) + S.H (E.b x) = x - diagonal f.f (diagonal S.G x) := by
  rw [← hx,S.only,on_letter,on_letter,map_neg,S.only,diagonal_letter,diagonal_letter,
    ← neg_add,← map_add,S.hom,map_sub,neg_sub]

#print axioms filtered
#print axioms shift
#print axioms unary
end Splitting
end StrictDG
end HigherReconstruction.Characteristic
end
