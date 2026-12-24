import HigherReconstruction.GYMinimal
import HigherReconstruction.JJFactors

/-! The local split residue character of an arbitrary actual minimal
presentation of the common algebra in Theorem 7.5. No Brown-Wemyss list,
no chosen extra Jacobi model, and no pre-existing augmentation on A. -/
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Blocks
open PCDual.GZ.Jacobi
universe u
variable {k A L : Type u} [Field k] [Ring A] [Algebra k A] [Fintype L]

theorem originalCharacterFromMinimalPresentation75 (ρ : MinPres k L A) :
    ∃ p : Character k A, ∀ x : Free k L, p.χ (ρ.ρ x) = augFree k L x := by
  let pick (a : A) : Free k L := (ρ.onto a).choose
  have chosen (a : A) : ρ.ρ (pick a) = a := (ρ.onto a).choose_spec
  let c₀ (a : A) : k := augFree k L (pick a)
  have read (x : Free k L) : c₀ (ρ.ρ x) = augFree k L x := by
    have h : ρ.ρ (pick (ρ.ρ x) - x) = 0 := by
      rw [map_sub,chosen,sub_self]
    have h₀ := Van.one.mp ((ρ.minimal _ h).mono (by decide))
    rw [map_sub] at h₀
    exact sub_eq_zero.mp h₀
  let χ : A →ₐ[k] k := {
    toFun := c₀
    map_zero' := by rw [← map_zero ρ.ρ,read,map_zero]
    map_one' := by rw [← map_one ρ.ρ,read,map_one]
    map_add' := by
      intro a b
      obtain ⟨x,rfl⟩ := ρ.onto a
      obtain ⟨y,rfl⟩ := ρ.onto b
      calc
        c₀ (ρ.ρ x + ρ.ρ y) = c₀ (ρ.ρ (x+y)) := congrArg c₀ (map_add ρ.ρ x y).symm
        _ = augFree k L (x+y) := read _
        _ = augFree k L x + augFree k L y := map_add _ _ _
        _ = c₀ (ρ.ρ x) + c₀ (ρ.ρ y) := by rw [read,read]
    map_mul' := by
      intro a b
      obtain ⟨x,rfl⟩ := ρ.onto a
      obtain ⟨y,rfl⟩ := ρ.onto b
      calc
        c₀ (ρ.ρ x * ρ.ρ y) = c₀ (ρ.ρ (x*y)) := congrArg c₀ (map_mul ρ.ρ x y).symm
        _ = augFree k L (x*y) := read _
        _ = augFree k L x * augFree k L y := map_mul _ _ _
        _ = c₀ (ρ.ρ x) * c₀ (ρ.ρ y) := by rw [read,read]
    commutes' := by
      intro a
      rw [← ρ.ρ.commutes a,read,(augFree k L).commutes] }
  have units (a : A) : IsUnit a ↔ χ a ≠ 0 := by
    constructor
    · intro h
      exact (h.map χ).ne_zero
    · obtain ⟨x,rfl⟩ := ρ.onto a
      intro h
      change c₀ (ρ.ρ x) ≠ 0 at h
      rw [read] at h
      exact (HigherReconstruction.PCDual.GZ.Jacobi.free_unit h).map ρ.ρ
  exact ⟨⟨χ,units⟩,read⟩

#print axioms originalCharacterFromMinimalPresentation75
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Blocks
end
