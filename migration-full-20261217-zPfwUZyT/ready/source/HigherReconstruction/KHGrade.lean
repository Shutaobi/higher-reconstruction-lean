import HigherReconstruction.KHBlocks

/-! The periodic unfolding and the integral Laurent sheets have identical coordinate submodules. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.MF.ProbeModel
open PointRecovery.Morita PointRecovery.Morita.Z2 DiagonalRight DiagonalRect
open HHPrimitive Roll Unroll
universe u v
set_option maxHeartbeats 1300000
set_option maxRecDepth 7000
set_option synthInstance.maxHeartbeats 170000
variable {k S : Type u} [Field k] [CommRing S] [Algebra k S] {m n : ℕ} {f : S}
  {i j l : ℤ}
variable (k)
theorem table_iff (x : Ambient S m n) (i : ℤ) :
    table S m n x ∈ (slots m n).entries (slots m n) S i ↔ x ∈ V k i := by
  rcases Int.emod_two_eq_zero_or_one i with e|e
  · rw [even_slots e]
    constructor
    · rintro ⟨h,g⟩
      let a : E S m n := ((LinearMap.toMatrix (basis S n) (basis S n)).symm
        (table S m n x).toBlocks₁₁, (LinearMap.toMatrix (basis S m) (basis S m)).symm
        (table S m n x).toBlocks₂₂)
      have he : β k a = x := by
        apply (table S m n).injective
        rw [even_table]
        simpa only [a,LinearEquiv.apply_symm_apply,h,g] using
          (Matrix.fromBlocks_toBlocks (table S m n x))
      exact he ▸ β_mem k e a
    · intro hx
      obtain ⟨a,rfl⟩ := β_onto k e hx
      rw [even_table]
      exact ⟨rfl,rfl⟩
  · rw [odd_slots e]
    constructor
    · rintro ⟨h,g⟩
      let b : U S m n := ((LinearMap.toMatrix (basis S n) (basis S m)).symm
        (table S m n x).toBlocks₂₁, (LinearMap.toMatrix (basis S m) (basis S n)).symm
        (table S m n x).toBlocks₁₂)
      have he : γ k b = x := by
        apply (table S m n).injective
        rw [odd_table]
        simpa only [b,LinearEquiv.apply_symm_apply,h,g] using
          (Matrix.fromBlocks_toBlocks (table S m n x))
      exact he ▸ γ_mem k e b
    · intro hx
      obtain ⟨b,rfl⟩ := γ_onto k e hx
      rw [odd_table]
      exact ⟨rfl,rfl⟩

#print axioms table_iff

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.MF.ProbeModel
