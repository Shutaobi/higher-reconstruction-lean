import HigherReconstruction.HR67SameFFiniteCechStructureSlotTopIso

/-! The particular `ΓIso` of the original Čech slot is its actual
open-subscheme top-section isomorphism. Both comparisons on the
ambient section ring differ only by the unique retag of the same
original open, not by a new choice of section identification. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable (X : Scheme.{u}) [CompactSpace X]
  (s : Finset (Fin (nativeSameFFiniteAffineSize X)))

theorem nativeSameFFiniteCechStructureSlotTopIso_scheme_hom :
    let U := nativeSameFFiniteCechStructureSlotOpen X s
    (nativeSameFFiniteCechStructureSlotTopIso X s).hom = U.topIso.hom := by
  let U := nativeSameFFiniteCechStructureSlotOpen X s
  let S : (U : Scheme).Opens := U.ι ⁻¹ᵁ (⊤ : X.Opens)
  let A : X.Opens := U.ι ''ᵁ S
  let B : X.Opens := U.ι.opensRange ⊓ ⊤
  let e : B = U := by
    change U.ι.opensRange ⊓ (⊤ : X.Opens) = U
    rw [Scheme.Opens.opensRange_ι, inf_top_eq]
  let p : op A ⟶ op B :=
    ((eqToIso (U.ι.image_preimage_eq_opensRange_inter (⊤ : X.Opens)).symm).op).hom
  let q : op B ⟶ op U := eqToHom (congrArg op e)
  let k : op A ⟶ op U := ((eqToIso U.ι_image_top.symm).op).hom
  change ((U.ι.appIso S).inv ≫ X.presheaf.map p) ≫ X.presheaf.map q = X.presheaf.map k
  rw [Scheme.Opens.ι_appIso]
  change (𝟙 (Γ(X, A)) ≫ X.presheaf.map p) ≫ X.presheaf.map q = X.presheaf.map k
  rw [Category.id_comp, ← Functor.map_comp]
  exact congrArg (fun j : op A ⟶ op U => X.presheaf.map j) (Subsingleton.elim _ _)

#print axioms nativeSameFFiniteCechStructureSlotTopIso_scheme_hom
end HigherReconstruction.D5ActualAffine
end
