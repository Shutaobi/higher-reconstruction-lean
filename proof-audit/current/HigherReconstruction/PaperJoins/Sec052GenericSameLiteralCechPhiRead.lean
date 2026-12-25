import HigherReconstruction.PaperJoins.Sec052GenericSameReadFromFractions
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
universe u
variable {X Y A B C D : Type u}
/-- Exact pointwise comparison of local-cohomology transports across the
two already marked charts and the literal stable-to-H0 map. -/
theorem sameLiteralCechPhiRead52 (c : X ≃ A) (d : Y ≃ B)
    (p p₀ : X ≃ C) (q q₀ : Y ≃ D) (φ φ₀ : C ≃ D)
    (hp : ∀ x, p x = p₀ x) (hq : ∀ y, q y = q₀ y)
    (hφ : ∀ z, φ₀ z = φ z) (z : A) :
    q (d.symm (((c.symm.trans ((p₀.trans φ₀).trans q₀.symm)).trans d) z)) =
      φ (p (c.symm z)) := by
  change q (d.symm (d (q₀.symm (φ₀ (p₀ (c.symm z)))))) = _
  rw [d.symm_apply_apply]
  calc
    _ = q₀ (q₀.symm (φ₀ (p₀ (c.symm z)))) := hq _
    _ = φ₀ (p₀ (c.symm z)) := q₀.apply_symm_apply _
    _ = φ₀ (p (c.symm z)) := congrArg φ₀ (hp _).symm
    _ = _ := hφ _
#print axioms sameLiteralCechPhiRead52
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
end
