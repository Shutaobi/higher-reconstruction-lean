import D5ActualOpenSpecSectionIso

/-! The canonical section ring readers commute with the exact map
between the actual open affine charts. This is a cut compatibility,
not the global Γ–Spec adjunction or a chosen ring conjugacy. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X Y : Scheme.{u}} {R S : CommRingCat.{u}}

private theorem actualSchemeAppLE_hom_congr
    {C D : Scheme.{u}} {f g : C ⟶ D} (same : f = g)
    (U : D.Opens) (V : C.Opens) (hf : V ≤ f ⁻¹ᵁ U) (hg : V ≤ g ⁻¹ᵁ U) :
    f.appLE U V hf = g.appLE U V hg := by
  subst g
  rfl

private theorem actualΓSpec_forward_natural (a : R ⟶ S) :
    (Spec.map a).appTop ≫ (Scheme.ΓSpecIso S).hom = (Scheme.ΓSpecIso R).hom ≫ a := by
  calc
    _ = (Scheme.ΓSpecIso R).hom ≫
        ((Scheme.ΓSpecIso R).inv ≫ (Spec.map a).appTop) ≫ (Scheme.ΓSpecIso S).hom := by
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
    _ = _ := by
      rw [← Scheme.ΓSpecIso_inv_naturality a]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem nativeActualOpenSpecSectionIso_pullbackFace
    (g : Y ⟶ X)
    (j : Spec R ⟶ X) (k : Spec S ⟶ Y) [IsOpenImmersion j] [IsOpenImmersion k]
    (a : R ⟶ S) (actual : k ≫ g = Spec.map a ≫ j)
    (cuts : k.opensRange ≤ g ⁻¹ᵁ j.opensRange) :
    g.appLE j.opensRange k.opensRange cuts ≫ (nativeActualOpenSpecSectionIso k).hom =
      (nativeActualOpenSpecSectionIso j).hom ≫ a := by
  have hX : (⊤ : (Spec R).Opens) ≤ j ⁻¹ᵁ j.opensRange :=
    le_of_eq (j.preimage_opensRange).symm
  have hY : (⊤ : (Spec S).Opens) ≤ k ⁻¹ᵁ k.opensRange :=
    le_of_eq (k.preimage_opensRange).symm
  have first := Scheme.appLE_comp_appLE k g j.opensRange k.opensRange (⊤ : (Spec S).Opens) cuts hY
  have second := Scheme.appLE_comp_appLE (Spec.map a) j j.opensRange (⊤ : (Spec R).Opens)
    (⊤ : (Spec S).Opens) hX le_rfl
  have hface : g.appLE j.opensRange k.opensRange cuts ≫ k.appLE k.opensRange ⊤ hY =
      j.appLE j.opensRange ⊤ hX ≫ (Spec.map a).appTop := by
    have ht : (Spec.map a).appLE (⊤ : (Spec R).Opens) (⊤ : (Spec S).Opens) le_rfl =
        (Spec.map a).appTop := Scheme.Hom.appLE_eq_app (Spec.map a)
    rw [ht] at second
    rw [first, second]
    exact actualSchemeAppLE_hom_congr actual _ _ _ _
  change g.appLE j.opensRange k.opensRange cuts ≫
      (k.appLE k.opensRange ⊤ hY ≫ (Scheme.ΓSpecIso S).hom) =
    (j.appLE j.opensRange ⊤ hX ≫ (Scheme.ΓSpecIso R).hom) ≫ a
  rw [← Category.assoc, hface, Category.assoc, actualΓSpec_forward_natural, Category.assoc]

#print axioms nativeActualOpenSpecSectionIso_pullbackFace
end HigherReconstruction.D5ActualAffine
end
