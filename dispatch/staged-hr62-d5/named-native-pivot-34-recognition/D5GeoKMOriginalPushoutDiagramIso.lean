import D5GeoKMNamedPrincipalLocalizationPushout

/-! Compare the two true pushouts of two isomorphic spans, with
all four structural projection reads. This is categorical and
keeps concrete completed rings out of equality elaboration. -/
noncomputable section
namespace HigherReconstruction.D5Contact.HROriginalPushoutDiagramIso
open CategoryTheory CategoryTheory.Limits
universe u v
variable {C : Type u} [Category.{v} C]
variable {R A B Q R' A' B' Q' : C}
variable {f : R ⟶ A} {g : R ⟶ B} {h : A ⟶ Q} {k : B ⟶ Q}
variable {f' : R' ⟶ A'} {g' : R' ⟶ B'} {h' : A' ⟶ Q'} {k' : B' ⟶ Q'}

private theorem twistedPushout_square (P' : IsPushout f' g' h' k') (eR : R ≅ R') (eA : A ≅ A') (eB : B ≅ B')
    (hf : f ≫ eA.hom = eR.hom ≫ f') (hg : g ≫ eB.hom = eR.hom ≫ g') :
    f ≫ (eA.hom ≫ h') = g ≫ (eB.hom ≫ k') := by
  rw [← Category.assoc, hf, Category.assoc, P'.w, ← Category.assoc, ← hg, Category.assoc]

private theorem twistedPushout_inverse {D D' : C} {p : R ⟶ D} {p' : R' ⟶ D'}
    (eR : R ≅ R') (eD : D ≅ D') (hp : p ≫ eD.hom = eR.hom ≫ p') :
    p' ≫ eD.inv = eR.inv ≫ p := by
  apply (cancel_epi eR.hom).mp
  rw [← Category.assoc, ← hp, Category.assoc, eD.hom_inv_id, Category.comp_id,
    ← Category.assoc, eR.hom_inv_id, Category.id_comp]

variable (P : IsPushout f g h k) (P' : IsPushout f' g' h' k')
variable (eR : R ≅ R') (eA : A ≅ A') (eB : B ≅ B')
variable (hf : f ≫ eA.hom = eR.hom ≫ f') (hg : g ≫ eB.hom = eR.hom ≫ g')

def originalPushoutDiagramIso : Q ≅ Q' where
  hom := P.desc (eA.hom ≫ h') (eB.hom ≫ k') (twistedPushout_square P' eR eA eB hf hg)
  inv := P'.desc (eA.inv ≫ h) (eB.inv ≫ k) (twistedPushout_square P eR.symm eA.symm eB.symm
    (twistedPushout_inverse eR eA hf) (twistedPushout_inverse eR eB hg))
  hom_inv_id := by
    apply P.hom_ext
    · rw [← Category.assoc, P.inl_desc, Category.assoc, P'.inl_desc, ← Category.assoc,
        eA.hom_inv_id, Category.id_comp, Category.comp_id]
    · rw [← Category.assoc, P.inr_desc, Category.assoc, P'.inr_desc, ← Category.assoc,
        eB.hom_inv_id, Category.id_comp, Category.comp_id]
  inv_hom_id := by
    apply P'.hom_ext
    · rw [← Category.assoc, P'.inl_desc, Category.assoc, P.inl_desc, ← Category.assoc,
        eA.inv_hom_id, Category.id_comp, Category.comp_id]
    · rw [← Category.assoc, P'.inr_desc, Category.assoc, P.inr_desc, ← Category.assoc,
        eB.inv_hom_id, Category.id_comp, Category.comp_id]

theorem originalPushoutDiagramIso_left :
    h ≫ (originalPushoutDiagramIso P P' eR eA eB hf hg).hom = eA.hom ≫ h' :=
  P.inl_desc _ _ (twistedPushout_square P' eR eA eB hf hg)

theorem originalPushoutDiagramIso_right :
    k ≫ (originalPushoutDiagramIso P P' eR eA eB hf hg).hom = eB.hom ≫ k' :=
  P.inr_desc _ _ (twistedPushout_square P' eR eA eB hf hg)

#print axioms originalPushoutDiagramIso_left
#print axioms originalPushoutDiagramIso_right
end HigherReconstruction.D5Contact.HROriginalPushoutDiagramIso
