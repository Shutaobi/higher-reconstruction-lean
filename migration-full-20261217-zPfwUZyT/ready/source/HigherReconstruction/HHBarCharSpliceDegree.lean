import HigherReconstruction.HHBarCharSplice

/-! Each nonempty connector remains a finite word of length at
least three, so its augmentation vanishes strictly. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct
variable {k A : Type*} [Field k] {g : A → ℤ} {p q n : ℤ}
set_option maxHeartbeats 640000


namespace Splice
variable (D : RawDG k g)
set_option maxHeartbeats 900000

theorem high {v w : V k A} (hv : v ∈ AtLeast k A 2) (a : L k A)
    (hw : w ∈ AtLeast k A 2) : mix D v a w ∈ AtLeast k A 3 := by
  apply on_cells (P:=fun z => mix D z a w ∈ AtLeast k A 3) v hv
  · simp
  · intro u v h j; rw [map_add,LinearMap.add_apply,LinearMap.add_apply]; exact Submodule.add_mem _ h j
  · intro r v h; rw [map_smul,LinearMap.smul_apply,LinearMap.smul_apply]; exact Submodule.smul_mem _ _ h
  · intro b u c
    apply on_cells (P:=fun z => mix D (letter b*u*letter c) a z ∈ AtLeast k A 3) w hw
    · simp
    · intro u v h j; rw [map_add]; exact Submodule.add_mem _ h j
    · intro r v h; rw [map_smul]; exact Submodule.smul_mem _ _ h
    · intro d r e
      rw [mul_assoc (letter d),mix_cell,←mul_assoc _ _ (r*letter e),←mul_assoc _ r]
      have m (x : V k A) : x ∈ AtLeast k A 0 := (Finsupp.mem_supported k _).mpr
        (fun i _ => Nat.zero_le _)
      exact atLeast_mul (atLeast_mul (atLeast_mul (atLeast_mul
        (atLeast_letter _) (m _)) (atLeast_letter _)) (m _)) (atLeast_letter _)

theorem mix_grade {v w : V k A} {a : L k A}
    (hv : v ∈ Homogeneous k g p) (ha : Grade g q a) (hw : w ∈ Homogeneous k g n) :
    mix D v a w ∈ Homogeneous k g (p+q+n+2) := by
  apply map_mem_of_single (((mix D).flip a).flip w) v
  intro i hi
  apply map_mem_of_single (mix D (word (FreeMonoid.toList i)) a) w
  intro j hj
  have l : degree g (FreeMonoid.toList i) = p := (Finsupp.mem_supported k _).mp hv hi
  have r : degree g (FreeMonoid.toList j) = n := (Finsupp.mem_supported k _).mp hw hj
  change mix D (word (FreeMonoid.toList i)) a (word (FreeMonoid.toList j)) ∈ _
  generalize FreeMonoid.toList i = u at l ⊢
  generalize FreeMonoid.toList j = z at r ⊢
  cases u using List.reverseRecOn with
  | nil => rw [word_nil,mix_empty]; exact Submodule.zero_mem _
  | append_singleton u b =>
    cases z with
    | nil => rw [word_nil,mix_end]; exact Submodule.zero_mem _
    | cons c z =>
      rw [show word (k:=k) (u++[b]) = word u * letter (letter₀ k b) by
            rw [letter₀,letter_single,one_smul,←word_append],
          show word (k:=k) (c::z) = letter (letter₀ k c) * word z by
            rw [letter₀,letter_single,one_smul,←word_append]; rfl,
          mix_cell]
      rw [degree_append,show degree g [b]=g b by simp [degree]] at l
      rw [show c::z = [c]++z by rfl,degree_append,show degree g [c]=g c by simp [degree]] at r
      rw [show p+q+n+2=degree g u + ((g b+q+1+g c+1)+degree g z) by omega]
      exact grade_mul (word_grade g u) (grade_mul
        (letter_grade (graded_mul D (graded_mul D (atom_grade g b) ha) (atom_grade g c))) (word_grade g z))

theorem mix_piece {v w : V k A} {a : L k A}
    (hv : v ∈ piece k g p) (ha : Grade g q a) (hw : w ∈ piece k g n) :
    mix D v a w ∈ piece k g (p+q+n) := by
  refine ⟨atLeast_mono (high D hv.1 a hw.1) (by decide),?_⟩
  rw [show p+q+n-2=p-2+q+(n-2)+2 by omega]
  exact mix_grade D hv.2 ha hw.2

#print axioms mix_piece
#print axioms high
end Splice
end HigherReconstruction.Characteristic.DiagonalBar
