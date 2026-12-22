import HigherReconstruction.HR67SameFOriginalOpenChartToBase

/-! The normalized affine inclusion used by the original finite atlas
is natural for the actual section restriction between two opens.
The proof uses the original open-subscheme map and the canonical
Gamma–Spec coordinates, not only equality of image sets. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMSpecHomBySections
universe u
variable {X : Scheme.{u}} {A B : CommRingCat.{u}} (U W : X.Opens) (h : W ≤ U)

theorem nativeSameFOpenTopIso_face :
    X.presheaf.map (homOfLE h).op ≫ W.topIso.inv =
      U.topIso.inv ≫ (X.homOfLE h).appTop :=
  (Scheme.restrictFunctorΓ (X := X)).inv.naturality (homOfLE h).op

theorem nativeSameFOpenSpecGammaIncl_face
    (eU : Spec A ≅ (U : Scheme)) (eW : Spec B ≅ (W : Scheme)) :
    Spec.map (X.presheaf.map (homOfLE h).op) ≫ nativeSameFOpenSpecGammaIncl U eU =
      nativeSameFOpenSpecGammaIncl W eW := by
  let d : Γ(X, U) ⟶ Γ(X, W) := X.presheaf.map (homOfLE h).op
  let cU := nativeSameFOpenChartSectionIso U eU
  let cW := nativeSameFOpenChartSectionIso W eW
  let r : Spec B ⟶ Spec A := eW.hom ≫ X.homOfLE h ≫ eU.inv
  let k : A ⟶ B := (Scheme.ΓSpecIso A).inv ≫ r.appTop ≫ (Scheme.ΓSpecIso B).hom
  have hr : r ≫ eU.hom = eW.hom ≫ X.homOfLE h := by
    simp only [r, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have old : r ≫ (eU.hom ≫ U.ι) = eW.hom ≫ W.ι := by
    rw [← Category.assoc, hr, Category.assoc, X.homOfLE_ι h]
  have specRead : r = Spec.map k := by
    apply affineTarget_coordinate_ext
    rw [← Scheme.ΓSpecIso_inv_naturality k]
    simp only [k, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have appRead :
      eU.hom.appTop ≫ r.appTop = (X.homOfLE h).appTop ≫ eW.hom.appTop := by
    rw [← Scheme.comp_appTop, hr, Scheme.comp_appTop]
  have read : cU.hom ≫ k = d ≫ cW.hom := by
    calc
      _ = U.topIso.inv ≫ (eU.hom.appTop ≫ r.appTop) ≫ (Scheme.ΓSpecIso B).hom := by
        simp only [cU, k, nativeSameFOpenChartSectionIso, Iso.trans_hom, Iso.symm_hom,
          asIso_hom, Category.assoc, Iso.hom_inv_id_assoc]
      _ = U.topIso.inv ≫ ((X.homOfLE h).appTop ≫ eW.hom.appTop) ≫
          (Scheme.ΓSpecIso B).hom :=
        congrArg (fun m : Γ(U, ⊤) ⟶ Γ(Spec B, ⊤) =>
          U.topIso.inv ≫ m ≫ (Scheme.ΓSpecIso B).hom) appRead
      _ = _ := by
        have topRead : d ≫ W.topIso.inv = U.topIso.inv ≫ (X.homOfLE h).appTop :=
          nativeSameFOpenTopIso_face U W h
        simp only [cW, nativeSameFOpenChartSectionIso, Iso.trans_hom, Iso.symm_hom,
          asIso_hom, ← Category.assoc, topRead]
  have invRead : cU.inv ≫ d = k ≫ cW.inv := by
    apply (cancel_mono cW.hom).mp
    rw [Category.assoc, Category.assoc, cW.inv_hom_id, Category.comp_id, ← read,
      ← Category.assoc, cU.inv_hom_id, Category.id_comp]
  change Spec.map d ≫ (Spec.map cU.inv ≫ (eU.hom ≫ U.ι)) = Spec.map cW.inv ≫ (eW.hom ≫ W.ι)
  rw [← Category.assoc, ← Spec.map_comp, invRead, Spec.map_comp, Category.assoc, ← specRead, old]

#print axioms nativeSameFOpenTopIso_face
#print axioms nativeSameFOpenSpecGammaIncl_face
end HigherReconstruction.D5ActualAffine
end
