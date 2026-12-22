import HigherReconstruction.DiagonalStrictComparison

/-! # Grade projection on finitely supported letters, without boundedness hypotheses -/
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

def cut (g : A → ℤ) (p : ℤ) : L k A →ₗ[k] L k A := select (fun a => decide (g a = p))

theorem cut_apply (g : A → ℤ) (p : ℤ) (x : L k A) (a : A) :
    cut g p x a = if g a = p then x a else 0 := by
  classical
  change (x.filter (fun b => decide (g b = p) = true)) a = _
  rw [Finsupp.filter_apply]
  simp

theorem cut_grade (g : A → ℤ) (p : ℤ) (x : L k A) : Grade g p (cut g p x) := by
  intro a ha
  have e := Finsupp.mem_support_iff.mp ha
  rw [cut_apply] at e
  by_contra hn
  exact e (if_neg hn)

theorem cut_fixed {x : L k A} (hx : Grade g p x) : cut g p x = x := by
  ext a
  rw [cut_apply]
  by_cases m : a ∈ x.support
  · rw [if_pos (hx a m)]
  · rw [Finsupp.notMem_support_iff.mp m]
    split <;> rfl

theorem cut_killed {x : L k A} (hx : Grade g p x) (hp : p ≠ q) :
    cut g q x = 0 := by
  ext a
  rw [cut_apply,Finsupp.zero_apply]
  by_cases m : a ∈ x.support
  · rw [if_neg ((hx a m).symm ▸ hp : g a ≠ q)]
  · rw [Finsupp.notMem_support_iff.mp m]
    split <;> rfl

theorem cut_natural (l : L k A →ₗ[k] L k B) (t : ℤ)
    (d : ∀ {i : ℤ} {x}, Grade g i x → Grade h (i+t) (l x)) (p : ℤ) (x : L k A) :
    cut h (p+t) (l x) = l (cut g p x) := by
  induction x using letter_ind with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | smul c i ih => simp only [map_smul,ih]
  | basis i =>
    by_cases e : g i = p
    · subst p
      rw [cut_fixed (d (atom_grade g i)),cut_fixed (atom_grade g i)]
    · rw [cut_killed (d (atom_grade g i)) (by omega),cut_killed (atom_grade g i) e,map_zero]

theorem cut_map (p : ℤ) (x : L k A) : cut h p (f.f x) = f.f (cut g p x) := by
  simpa only [add_zero] using
    cut_natural (g:=g) (h:=h) f.f 0 (fun {_ _} hx => by rw [add_zero]; exact f.grade hx) p x

theorem reflect_grade (hi : Function.Injective f.f) {x : L k A} (hx : Grade h p (f.f x)) :
    Grade g p x := by
  have e := hi ((f.cut_map p x).symm.trans (cut_fixed hx))
  exact e ▸ cut_grade g p x

theorem cut_range {x : L k B} (hx : x ∈ LinearMap.range f.f) (p : ℤ) :
    cut h p x ∈ LinearMap.range f.f := by
  obtain ⟨a,rfl⟩ := hx
  exact ⟨_,(f.cut_map p a).symm⟩

#print axioms cut_natural
#print axioms reflect_grade
end StrictDG
end HigherReconstruction.Characteristic
end
