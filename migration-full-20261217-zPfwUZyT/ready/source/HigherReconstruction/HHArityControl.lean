import HigherReconstruction.HHArityElimination

/-!
# Negative regression: I + E₁₀
The diagonal alone inverts neither the differential nor the residual.
-/

namespace HigherReconstruction.HHArityCone.Control

def shear : ℤ × ℤ →+ ℤ × ℤ where
  toFun x := (x.1, x.1+x.2)
  map_zero' := by simp
  map_add' x y := by
    apply Prod.ext
    · rfl
    · simp only [Prod.fst_add, Prod.snd_add]; abel

def e₀ : ℤ × ℤ := (1,0)
def e₁ : ℤ × ℤ := (0,1)

theorem diagonal_identity :
    (∀ x, (shear x).1 = x.1) ∧ (∀ x, x.1 = 0 → (shear x).2 = x.2) := by
  exact ⟨fun _ => rfl, fun x hx => show x.1+x.2 = x.2 by rw [hx, zero_add]⟩

theorem naive_lift_fails : shear e₀ ≠ e₀ ∧ e₀ - shear e₀ = -e₁ := by decide

theorem corrected_lift (x : ℤ × ℤ) : shear x = e₀ ↔ x = e₀ - e₁ := by
  constructor
  · intro h
    have a : x.1 = 1 := congrArg Prod.fst h
    have b : x.1+x.2 = 0 := congrArg Prod.snd h
    apply Prod.ext
    · exact a
    · change x.2 = 0-1
      omega
  · intro h
    rw [h]
    decide

/-- The shift cannot be ignored: the cone layer of index one in degree
zero can be nontrivial on the source side even if the target is zero. -/
theorem shifted_ceiling : max (0 : ℤ).toNat ((0:ℤ)+1).toNat ≠ (0:ℤ).toNat := by decide

end HigherReconstruction.HHArityCone.Control
