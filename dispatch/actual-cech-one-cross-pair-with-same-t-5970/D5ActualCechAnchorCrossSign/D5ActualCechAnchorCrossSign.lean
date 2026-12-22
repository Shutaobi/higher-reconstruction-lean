import D5ActualOriginalCechAnchorDiagonalSummand
import HigherReconstruction.D5GeoCechSquare

/-! The cross-sign identity for insertion of the local Čech anchor.
It is the existing ordered two-deletion cancellation, normalized to
the signs in h d and d h; no new ordering calculation is used. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open HigherReconstruction.D5Contact.Formal.Geometry.Cech

theorem nativeActualCechAnchor_erase_other {m : ℕ} (s : Finset (Fin m))
    (a b : Fin m) (ha : a ∉ s) (hb : b ∈ s) :
    (insert a s).erase b = insert a (s.erase b) := by
  have hne : b ≠ a := fun e => ha (e ▸ hb)
  ext j
  by_cases hj : j = b
  · subst j
    simp [Finset.mem_erase, hne]
  · simp [Finset.mem_erase, hj]

theorem nativeActualCechAnchor_crossSign {m : ℕ} (s : Finset (Fin m))
    (a b : Fin m) (ha : a ∉ s) (hb : b ∈ s) :
    sign (insert a s) a * sign (insert a s) b =
      -(sign s b * sign (insert a (s.erase b)) a) := by
  let S := insert a s
  have erase_a : S.erase a = s := by
    ext j
    by_cases hj : j = a
    · subst j
      simp [S, ha]
    · simp [S, Finset.mem_erase, hj]
  have erase_b : S.erase b = insert a (s.erase b) :=
    nativeActualCechAnchor_erase_other s a b ha hb
  have aS : a ∈ S := Finset.mem_insert_self _ _
  have bS : b ∈ S.erase a := erase_a.symm ▸ hb
  let p : Pairs S := ⟨⟨a, aS⟩, ⟨b, bS⟩⟩
  have swap := flip_weight S p
  change sign S b * sign (S.erase b) a = -(sign S a * sign (S.erase a) b) at swap
  let α := sign S a
  let β := sign S b
  let γ := sign s b
  let δ := sign (insert a (s.erase b)) a
  have scaled : β * δ = -(α * γ) := by
    simpa only [erase_a, erase_b] using swap
  have hα : α * α = 1 := nativeActualCechSign_mul_self S a
  have hδ : δ * δ = 1 := nativeActualCechSign_mul_self (insert a (s.erase b)) a
  change α * β = -(γ * δ)
  calc
    α * β = α * β * (δ * δ) := by rw [hδ, mul_one]
    _ = α * (β * δ) * δ := by ring
    _ = α * (-(α * γ)) * δ := by rw [scaled]
    _ = -((α * α) * (γ * δ)) := by ring
    _ = -(γ * δ) := by rw [hα, one_mul]

#print axioms nativeActualCechAnchor_erase_other
#print axioms nativeActualCechAnchor_crossSign
end HigherReconstruction.D5ActualAffine
end
