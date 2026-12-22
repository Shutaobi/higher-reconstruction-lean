import HigherReconstruction.DiagonalStrictCut

/-! # Extracting a homogeneous summand of a linear map on suspended letters -/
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

def component (g : A → ℤ) (h : B → ℤ) (t : ℤ) (l : L k A →ₗ[k] L k B) :
    L k A →ₗ[k] L k B :=
  Finsupp.linearCombination k (fun i => cut h (g i+t) (l (letter₀ k i)))

theorem component_atom (g : A → ℤ) (h : B → ℤ) (t : ℤ) (l : L k A →ₗ[k] L k B) (i : A) :
    component g h t l (letter₀ k i) = cut h (g i+t) (l (letter₀ k i)) := by
  rw [component,letter₀,Finsupp.linearCombination_single,one_smul]

theorem component_apply (h : B → ℤ) (t : ℤ) (l : L k A →ₗ[k] L k B)
    {x : L k A} (hx : Grade g p x) : component g h t l x = cut h (p+t) (l x) := by
  suffices e : ∀ y : L k A, component g h t l (cut g p y) = cut h (p+t) (l (cut g p y)) by
    simpa only [cut_fixed hx] using e x
  intro y
  induction y using letter_ind with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | smul c i ih => simp only [map_smul,ih]
  | basis i =>
    by_cases e : g i = p
    · subst p
      rw [cut_fixed (atom_grade g i),component_atom]
    · rw [cut_killed (atom_grade g i) e,map_zero,map_zero,map_zero]

theorem sub_grade {x y : L k A} (hx : Grade g p x) (hy : Grade g p y) :
    Grade g p (x-y) := by
  simpa only [map_sub,cut_fixed hx,cut_fixed hy] using cut_grade g p (x-y)

theorem add_grade {x y : L k A} (hx : Grade g p x) (hy : Grade g p y) :
    Grade g p (x+y) := by
  simpa only [map_add,cut_fixed hx,cut_fixed hy] using cut_grade g p (x+y)

theorem neg_grade {x : L k A} (hx : Grade g p x) : Grade g p (-x) := by
  simpa only [map_neg,cut_fixed hx] using cut_grade g p (-x)

#print axioms component_apply
end StrictDG
end HigherReconstruction.Characteristic
end
