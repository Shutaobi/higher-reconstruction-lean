import HigherReconstruction.HHBarCharBiLengthSlice

/-! Fixed-length projection attaches the literal two outside letters
and projects only the actual middle word. This is a computation on the
original Finsupp tensor words, not a comparison to a different bar. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap

variable {k A : Type*} [Field k]

theorem lengthPick_wordCell (n : ℕ) (i : A) (w : List A) (j : A) :
    lengthPick (n+2) (word (k:=k) [i] * word w * word [j]) =
      word [i] * lengthPick n (word w) * word [j] := by
  have join : word (k:=k) [i] * word w * word [j] = word ([i] ++ w ++ [j]) := by
    simp only [word_append]
  rw [join,lengthPick_word,lengthPick_word]
  by_cases h : w.length=n
  · have e : ([i] ++ w ++ [j]).length=n+2 := by
      simp only [List.length_append,List.length_singleton]
      omega
    rw [if_pos e,if_pos h,join]
  · have e : ([i] ++ w ++ [j]).length≠n+2 := by
      simp only [List.length_append,List.length_singleton]
      omega
    rw [if_neg e,if_neg h,mul_zero,zero_mul]

theorem lengthPick_cell (n : ℕ) (a : L k A) (w : V k A) (b : L k A) :
    lengthPick (n+2) (letter a * w * letter b) = letter a * lengthPick n w * letter b := by
  induction a using letter_ind with
  | zero => simp
  | add x y hx hy => simp only [map_add,add_mul,hx,hy]
  | smul r x hx => simp only [map_smul,smul_mul_assoc,hx]
  | basis i =>
    rw [letter₀,letter_single,one_smul]
    induction b using letter_ind with
    | zero => simp
    | add x y hx hy => simp only [map_add,mul_add,hx,hy]
    | smul r x hx => simp only [map_smul,mul_smul_comm,hx]
    | basis j =>
      rw [letter₀,letter_single,one_smul]
      induction w using word_ind with
      | zero => simp
      | add x y hx hy => simp only [mul_add,add_mul,map_add,hx,hy]
      | smul r x hx => simp only [mul_smul_comm,smul_mul_assoc,map_smul,hx]
      | basis w => exact lengthPick_wordCell n i w j

#print axioms lengthPick_wordCell
#print axioms lengthPick_cell
end HigherReconstruction.Characteristic.DiagonalBar
