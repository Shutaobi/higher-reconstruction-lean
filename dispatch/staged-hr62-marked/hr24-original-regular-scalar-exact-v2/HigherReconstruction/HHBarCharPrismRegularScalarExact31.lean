import HigherReconstruction.DiagonalTowerComplex

/-! A constructive principal-scalar reduction of exactness. The proof
only inverts the given scalar on the stated terms; it does not apply
to arbitrary nonflat base change. -/
noncomputable section
namespace HigherReconstruction.DiagonalTower
universe u v

variable {R : Type u} [CommRing R] (C : Cochain.{u,v} R)

theorem principalScalar_exact_modulo31 (r : R)
    (regular : ∀ n : ℤ, Function.Injective (fun x : C.X n => r • x))
    (exact₀ : ∀ (n : ℤ) (x : C.X (n + 1)), C.d (n + 1) x = 0 →
      ∃ a : C.X n, C.d n a = x)
    (n : ℤ) (x : C.X (n + 1)) (y : C.X (n + 1 + 1))
    (h : C.d (n + 1) x = r • y) :
    ∃ (a : C.X n) (w : C.X (n + 1)), C.d n a = x - r • w := by
  have hy : C.d (n + 1 + 1) y = 0 := by
    apply regular (n + 1 + 1 + 1)
    change r • C.d (n + 1 + 1) y = r • (0 : C.X (n + 1 + 1 + 1))
    rw [smul_zero, ← map_smul (C.d (n + 1 + 1)), ← h, C.dd]
  obtain ⟨w, hw⟩ := exact₀ (n + 1) y hy
  have hx : C.d (n + 1) (x - r • w) = 0 := by
    rw [map_sub, map_smul, h, hw, sub_self]
  obtain ⟨a, ha⟩ := exact₀ n (x - r • w) hx
  exact ⟨a, w, ha⟩

#print axioms principalScalar_exact_modulo31
end HigherReconstruction.DiagonalTower
