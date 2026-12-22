import Mathlib.AlgebraicGeometry.OpenImmersion

/-! Pulling back the actual structure-sheaf sections of a principal open. -/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.Spectra

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
universe u

theorem w4PrincipalAppLE_read {R S : CommRingCat.{u}} (q : R) (f : R ⟶ S)
    (hu : (⊤ : (Spec S).Opens) ≤ Spec.map f ⁻¹ᵁ PrimeSpectrum.basicOpen q)
    (g : CommRingCat.of (Localization.Away q) ⟶ S)
    (hg : CommRingCat.ofHom (algebraMap R (Localization.Away q)) ≫ g = f) :
    (Spec.map f).appLE (PrimeSpectrum.basicOpen q) ⊤ hu ≫ (Scheme.ΓSpecIso S).hom =
      (StructureSheaf.basicOpenIso R q).hom ≫ g := by
  let U : (Spec R).Opens := PrimeSpectrum.basicOpen q
  let r : Γ(Spec R, ⊤) ⟶ Γ(Spec R, U) :=
    (Spec R).presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op
  have hRes : r ≫ (Spec.map f).appLE U ⊤ hu = (Spec.map f).appTop := by
    dsimp only [r]
    rw [Scheme.Hom.map_appLE]
    exact (Scheme.Hom.app_eq_appLE (Spec.map f) (U := ⊤)).symm
  have hconst : StructureSheaf.toOpen R U = (Scheme.ΓSpecIso R).inv ≫ r :=
    Scheme.toOpen_eq R U
  have hb : CommRingCat.ofHom (algebraMap R (Localization.Away q)) ≫
      (StructureSheaf.basicOpenIso R q).inv = StructureSheaf.toOpen R U :=
    CommRingCat.hom_ext (StructureSheaf.localization_toBasicOpen R q)
  have hRead : StructureSheaf.toOpen R U ≫ (StructureSheaf.basicOpenIso R q).hom =
      CommRingCat.ofHom (algebraMap R (Localization.Away q)) := by
    rw [← hb, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  apply (cancel_epi (StructureSheaf.toOpen R U)).mp
  calc
    _ = (Scheme.ΓSpecIso R).inv ≫
        (r ≫ (Spec.map f).appLE U ⊤ hu) ≫ (Scheme.ΓSpecIso S).hom := by
      change StructureSheaf.toOpen R U ≫
        ((Spec.map f).appLE U ⊤ hu ≫ (Scheme.ΓSpecIso S).hom) = _
      simp only [hconst, Category.assoc]
    _ = f := by
      rw [hRes, Scheme.ΓSpecIso_naturality, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    _ = CommRingCat.ofHom (algebraMap R (Localization.Away q)) ≫ g := hg.symm
    _ = _ := by rw [← Category.assoc, hRead]

#print axioms w4PrincipalAppLE_read

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.Spectra
end
