import HigherReconstruction.DiagonalStrictExistence

/-! # Assembling maps prescribed on each homogeneous piece -/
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

def assemble (g : A → ℤ) (l : ∀ _ : ℤ, L k A →ₗ[k] L k B) :
    L k A →ₗ[k] L k B :=
  Finsupp.linearCombination k (fun i => l (g i+1) (letter₀ k i))

theorem assemble_apply (l : ∀ _ : ℤ, L k A →ₗ[k] L k B)
    {x : L k A} (hx : Grade g (p-1) x) : assemble g l x = l p x := by
  suffices e : ∀ y : L k A, assemble g l (cut g (p-1) y) = l p (cut g (p-1) y) by
    simpa only [cut_fixed hx] using e x
  intro y
  induction y using letter_ind with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | smul c i ih => simp only [map_smul,ih]
  | basis i =>
    by_cases e : g i = p-1
    · rw [←e,cut_fixed (atom_grade g i),assemble,letter₀,
        Finsupp.linearCombination_single,one_smul,show g i+1=p by omega]
    · rw [cut_killed (atom_grade g i) e,map_zero,map_zero]

theorem injective_of_grade
    (hi : ∀ {i : ℤ} {x}, Grade g i x → f.f x = 0 → x = 0) :
    Function.Injective f.f := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  ext i
  have e := hi (cut_grade g (g i) x) (by rw [← f.cut_map,hx,map_zero])
  have j := DFunLike.congr_fun e i
  rwa [cut_apply,if_pos rfl] at j

#print axioms assemble_apply
#print axioms injective_of_grade
end StrictDG
end HigherReconstruction.Characteristic
end
