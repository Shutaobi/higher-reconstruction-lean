import HigherReconstruction.HHBarCharBiLengthCells

/-! The two real outside faces drop total length, so the exact top
projection of the original bar differential has only the two outside
differentials and the original middle differential. The right letter is
read with its actual suspension sign. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap

variable {k A : Type*} [Field k] {g : A → ℤ} (D : RawDG k g)

private theorem word_eq_letter₀_one (i : A) :
    letter (letter₀ k i) = (word [i] : V k A) := by
  rw [letter₀,letter_single,one_smul]

private theorem algebraicUpperWords_left_word (a : L k A) (w : List A) :
    left D a (word w) ∈ upperWords k A w.length := by
  cases w with
  | nil =>
    rw [word_nil,left_one]
    exact (upperWords k A 0).zero_mem
  | cons i w =>
    have e : word (k:=k) (i::w) = letter (letter₀ k i)*word w := calc
      _ = word [i]*word w := word_append [i] w
      _ = _ := congrArg (fun z : V k A => z*word w) (word_eq_letter₀_one i).symm
    rw [e,left_apply]
    refine supported_imp (upperWords_mul (upperWords_letter _) (upperWords_word _))
      (fun l hl => ?_)
    have he : 1+w.length ≤ (i::w).length := by
      simp only [List.length_cons]
      omega
    exact hl.trans he

private theorem algebraicUpperWords_right_word (c : L k A) (w : List A) :
    right D c (word w) ∈ upperWords k A w.length := by
  cases q : w.reverse with
  | nil =>
    have e : w = [] := by
      simpa only [List.reverse_reverse,List.reverse_nil] using congrArg List.reverse q
    rw [e,word_nil,right_one]
    exact (upperWords k A 0).zero_mem
  | cons i v =>
    have e : w = v.reverse ++ [i] := by
      simpa only [List.reverse_reverse,List.reverse_cons] using congrArg List.reverse q
    rw [e,word_append,← word_eq_letter₀_one,right_apply]
    refine supported_imp (upperWords_mul (upperWords_word _) (upperWords_letter _))
      (fun l hl => ?_)
    exact hl.trans (Nat.le_of_eq (by rw [List.length_append,List.length_singleton]))

theorem algebraicUpperWords_left (a : L k A) {n : ℕ} {x : V k A} (hx : x ∈ upperWords k A n) :
    left D a x ∈ upperWords k A n := by
  apply map_mem_of_single (V := upperWords k A n) (left D a) x
  intro i hi
  have h : (FreeMonoid.toList i).length ≤ n := (Finsupp.mem_supported k _).mp hx hi
  change left D a (word (FreeMonoid.toList i)) ∈ upperWords k A n
  exact supported_imp (algebraicUpperWords_left_word D a _) (fun _ hv => hv.trans h)

theorem algebraicUpperWords_right (a : L k A) {n : ℕ} {x : V k A} (hx : x ∈ upperWords k A n) :
    right D a x ∈ upperWords k A n := by
  apply map_mem_of_single (V := upperWords k A n) (right D a) x
  intro i hi
  have h : (FreeMonoid.toList i).length ≤ n := (Finsupp.mem_supported k _).mp hx hi
  change right D a (word (FreeMonoid.toList i)) ∈ upperWords k A n
  exact supported_imp (algebraicUpperWords_right_word D a _) (fun _ hv => hv.trans h)

theorem algebraicUpperWords_parity {n : ℕ} {x : V k A} (hx : x ∈ upperWords k A n) :
    parity g x ∈ upperWords k A n := by
  apply map_mem_of_single (V := upperWords k A n) (parity g) x
  intro i hi
  have h : (FreeMonoid.toList i).length ≤ n := (Finsupp.mem_supported k _).mp hx hi
  change parity g (word (FreeMonoid.toList i)) ∈ upperWords k A n
  rw [parity_word]
  exact (upperWords k A n).smul_mem _ (supported_imp (upperWords_word _) (fun _ hv => hv.trans h))

theorem lengthPick_bd_cell_top (n : ℕ) (a c : L k A) {w : V k A} (hw : w ∈ upperWords k A n) :
    lengthPick (n+2) (bd D (letter a * w * letter (θ g 1 c))) =
      letter (D.d a) * lengthPick n w * letter (θ g 1 c) +
      letter (θ g 1 a) * lengthPick n (D.b w) * letter (θ g 1 c) +
      letter (θ g 1 a) * lengthPick n (parity g w) * letter (θ g 1 (D.d c)) := by
  have hl := lengthPick_lower_zero (upperWords_mul
    (algebraicUpperWords_left D (θ g 1 a) hw) (upperWords_letter (θ g 1 c)))
  have hr0 : letter (θ g 1 a) * right D (θ g 1 c) (parity g w) ∈ upperWords k A (n+1) := by
    exact supported_imp (upperWords_mul (upperWords_letter (θ g 1 a))
      (algebraicUpperWords_right D (θ g 1 c) (algebraicUpperWords_parity (g:=g) hw)))
      (fun _ h => h.trans (by omega))
  have hr := lengthPick_lower_zero hr0
  rw [theta_d,sign_one,neg_one_smul,map_neg,mul_neg]
  simp only [bd_cell,map_add,hl,hr,add_zero,sub_eq_add_neg]
  simp only [map_neg,lengthPick_cell]

#print axioms algebraicUpperWords_left
#print axioms algebraicUpperWords_right
#print axioms algebraicUpperWords_parity
#print axioms lengthPick_bd_cell_top
end HigherReconstruction.Characteristic.DiagonalBar
