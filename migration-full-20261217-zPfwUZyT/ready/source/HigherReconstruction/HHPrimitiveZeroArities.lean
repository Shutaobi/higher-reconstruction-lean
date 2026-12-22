import HigherReconstruction.HHRebaseArrow

/-! The actual P₀ window at d=2 retains only suspended degree −1.
This checks its nonempty Taylor slots and its normalized empty Hochschild slot. -/
namespace HigherReconstruction.HHPrimitive.Rebase
open BarTriangular BarCoderivation BarVariation HHBarMap
universe u
variable {k R S A B V : Type u} [Field k] [Ring R] [Algebra k R]
  [Ring S] [Algebra k S] [AddCommGroup V] [Module k V]
  {M : Model k A R} {N : Model k B S}
  (m : ∀ a, M.m [a] = 0) (n : ∀ b, N.m [b] = 0)

private theorem zeroGrade (a : Cut.Index M.g (-1)) :
    (Cut.model M m (le_refl (-1))).g a = -1 :=
  le_antisymm (M.nonpos a.val) a.property

private theorem lengthDegree {I : Type u} (g : I → ℤ) (hg : ∀ a, g a = -1)
    (w : List I) : degree g w = -(w.length : ℤ) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change g a + degree g w = -((w.length + 1 : ℕ) : ℤ)
    rw [hg a, ih]
    omega

theorem zeroStage_arrow_higher
    (f : Arrow (Cut.model M m (le_refl (-1))) (Cut.model N n (le_refl (-1))))
    (w : List (Cut.Index M.g (-1))) (hw : 2 ≤ w.length) : f.f w = 0 := by
  by_contra nz
  obtain ⟨a, ha⟩ := Finsupp.support_nonempty_iff.mpr nz
  have h := f.grade w (by rintro rfl; simp at hw) a ha
  rw [zeroGrade n, lengthDegree _ (zeroGrade m)] at h
  omega

theorem zeroStage_cochain_wrong_length {p : ℤ}
    (f : cochains k V (Cut.model M m (le_refl (-1))).g
      (Cut.model M m (le_refl (-1))).u p)
    (w : List (Cut.Index M.g (-1))) (h : (w.length : ℤ) ≠ p) :
    f.val (word w) = 0 := by
  refine mem_cochains.mp f.property w (.inr ?_)
  rw [lengthDegree _ (zeroGrade m)]
  omega

theorem normalized_nullary_ne_zero_degree {g : A → ℤ} {e : A} {p : ℤ}
    (hp : p ≠ 0) (f : cochains k V g e p) : f.val (word []) = 0 := by
  exact mem_cochains.mp f.property [] (.inr (by change (0 : ℤ) ≠ -p; omega))

#print axioms zeroStage_arrow_higher
#print axioms zeroStage_cochain_wrong_length
#print axioms normalized_nullary_ne_zero_degree
end HigherReconstruction.HHPrimitive.Rebase
