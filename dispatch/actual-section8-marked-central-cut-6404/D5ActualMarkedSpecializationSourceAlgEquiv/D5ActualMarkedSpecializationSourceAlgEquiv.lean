import HigherReconstruction.D5GeoCechMarkedSpecialize

/-! Only the source carrier is transported along an R-algebra equivalence.
The target, its scalar action, and the literal reduction on generators stay fixed. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time.MarkedSpecialization
universe u
variable {R S Γ Γ' Δ : Type u} [CommRing R] [CommRing S]
  [Ring Γ] [Algebra R Γ] [Ring Γ'] [Algebra R Γ'] [Ring Δ] [Algebra S Δ]
  {f : FibreMap R S}
  (p : MarkedSpecialization (Γ := Γ) (Δ := Δ) f) (e : Γ' ≃ₐ[R] Γ)

def precomposeSource : MarkedSpecialization (Γ := Γ') (Δ := Δ) f where
  red := p.red.comp e.toRingEquiv.toRingHom
  scalars r := by
    change p.red (e (algebraMap R Γ' r)) = algebraMap S Δ (f.q r)
    rw [e.commutes, p.scalars]
  onto := p.onto.comp e.surjective
  kernel x := by
    change p.red (e x) = 0 ↔ ∃ y : Γ', f.t • y = x
    rw [p.kernel]
    have he (z : Γ') : e (f.t • z) = f.t • e z := by
      simp only [Algebra.smul_def, map_mul, e.commutes]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨z, rfl⟩ := e.surjective y
      exact ⟨z, e.injective ((he z).trans hy)⟩
    · rintro ⟨z, rfl⟩
      exact ⟨e z, (he z).symm⟩

theorem precomposeSource_red (x : Γ') :
    (p.precomposeSource e).red x = p.red (e x) := rfl

#print axioms precomposeSource
#print axioms precomposeSource_red
end HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time.MarkedSpecialization
end
