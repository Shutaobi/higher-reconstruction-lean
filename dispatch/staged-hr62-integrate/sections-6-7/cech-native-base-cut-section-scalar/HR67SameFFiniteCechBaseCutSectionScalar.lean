import HigherReconstruction.HR67SameFFiniteCechBaseCutSectionIso

/-! The literal section comparison for each cut slot respects the
scalar from the very same original base open. This is a ring-map
identity, prior to a module-linear or derived comparison. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}}

private theorem nativeSameFCechBaseCut_le_preimage (f : X ⟶ Spec R) (W : (Spec R).Opens)
    (s : Finset (Fin (nativeSameFFiniteAffineSize X))) :
    nativeSameFFiniteCechBaseCutSlotOpen f W s ≤ ((f ⁻¹ᵁ W).ι ≫ f) ⁻¹ᵁ W := by
  change nativeSameFFiniteCechBaseCutSlotOpen f W s ≤ (f ⁻¹ᵁ W).ι ⁻¹ᵁ (f ⁻¹ᵁ W)
  rw [Scheme.Opens.ι_preimage_self]
  exact le_top

abbrev nativeSameFFiniteCechBaseCutScalarSectionMap (f : X ⟶ Spec R) (W : (Spec R).Opens)
    (s : Finset (Fin (nativeSameFFiniteAffineSize X))) :
    Γ(Spec R, W) ⟶ Γ((f ⁻¹ᵁ W).toScheme, nativeSameFFiniteCechBaseCutSlotOpen f W s) :=
  Scheme.Hom.appLE ((f ⁻¹ᵁ W).ι ≫ f) W (nativeSameFFiniteCechBaseCutSlotOpen f W s)
    (nativeSameFCechBaseCut_le_preimage f W s)

theorem nativeSameFFiniteCechBaseCutSectionIso_scalar (f : X ⟶ Spec R) (W : (Spec R).Opens)
    (s : Finset (Fin (nativeSameFFiniteAffineSize X))) :
    let U := nativeSameFFiniteCechStructureSlotOpen X s
    Scheme.Hom.app (U.ι ≫ f) W ≫ (nativeSameFFiniteCechBaseCutSectionIso f W s).hom =
      nativeSameFFiniteCechBaseCutScalarSectionMap f W s := by
  let U := nativeSameFFiniteCechStructureSlotOpen X s
  let Y := f ⁻¹ᵁ W
  let p := U.ι ≫ f
  let q := Y.ι ≫ f
  let S := p ⁻¹ᵁ W
  let C := nativeSameFFiniteCechBaseCutSlotOpen f W s
  let h : C ≤ q ⁻¹ᵁ W := nativeSameFCechBaseCut_le_preimage f W s
  let P := p.resLE W S le_rfl
  let Q := q.resLE W C h
  let e := nativeSameFFiniteCechBaseCutSlotIso f W s
  have hz : e.hom ≫ C.ι ≫ Y.ι = S.ι ≫ U.ι :=
    nativeSameFFiniteCechBaseCutSlotIso_overX f W s
  have hh : P = e.hom ≫ Q := by
    apply (cancel_mono W.ι).mp
    calc
      _ = S.ι ≫ p := Scheme.Hom.resLE_comp_ι p le_rfl
      _ = (S.ι ≫ U.ι) ≫ f := (Category.assoc _ _ _).symm
      _ = (e.hom ≫ C.ι ≫ Y.ι) ≫ f :=
        congrArg (fun k : S.toScheme ⟶ X => k ≫ f) hz.symm
      _ = e.hom ≫ (C.ι ≫ q) := by simp only [q, Category.assoc]
      _ = e.hom ≫ (Q ≫ W.ι) :=
        congrArg (fun k => e.hom ≫ k) (Scheme.Hom.resLE_comp_ι q h).symm
      _ = _ := (Category.assoc _ _ _).symm
  have hsq : P ≫ (Iso.refl W.toScheme).hom = e.hom ≫ Q := by
    simpa only [Iso.refl_hom, Category.comp_id] using hh
  have hid : (nativeSameFCechCutSectionsOfOverIso W W (Iso.refl W.toScheme)).hom =
      𝟙 (Γ(Spec R, W)) := by
    unfold nativeSameFCechCutSectionsOfOverIso
    rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, asIso_hom, Iso.refl_inv, Scheme.id_appTop]
    simp
  have hg := nativeSameFCechCutSectionsOfOverIso_resLE_square p q W S W C le_rfl h
    (Iso.refl W.toScheme) e hsq
  rw [Scheme.Hom.appLE_eq_app, hid, Category.id_comp] at hg
  exact hg

#print axioms nativeSameFFiniteCechBaseCutSectionIso_scalar
end HigherReconstruction.D5ActualAffine
end
