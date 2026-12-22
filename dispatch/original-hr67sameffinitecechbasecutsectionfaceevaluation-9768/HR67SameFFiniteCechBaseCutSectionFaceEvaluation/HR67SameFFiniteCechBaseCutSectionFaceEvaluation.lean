import HigherReconstruction.HR67SameFFiniteCechBaseCutSectionIso
import HigherReconstruction.HR67SameFFiniteCechBaseCutSchemeSquares
import HigherReconstruction.HR67SameFFiniteCechActualBaseSlotFactors

/-! Every actual original face, evaluated at an arbitrary open of the
base, is the ordinary restriction on the corresponding old
intersection of the cut cover. This reads the very same sections
and applies also to the original pushed face through the checked
iterated-direct-image factor comparison. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}}

theorem nativeSameFFiniteCechBaseCutSectionIso_face_app (f : X ⟶ Spec R)
    (W : (Spec R).Opens) {s t : Finset (Fin (nativeSameFFiniteAffineSize X))} (a : s ⊆ t)
    (x : chartSections W (nativeSameFFiniteCechStructureBaseSlot f s)) :
    let Y := f ⁻¹ᵁ W
    let C := nativeSameFFiniteCechBaseCutSlotOpen f W s
    let D := nativeSameFFiniteCechBaseCutSlotOpen f W t
    let d : D ≤ C := nativeAtlasFiniteIntersection_subset (nativeSameFFiniteCechBaseCutCoverOpen f W) a
    (nativeSameFFiniteCechBaseCutSectionIso f W t).hom.hom
        (((nativeSameFFiniteCechStructureBaseSlotRestriction f a).val.app (op W)).hom x) =
      ((Y : Scheme).presheaf.map (homOfLE d).op).hom
        ((nativeSameFFiniteCechBaseCutSectionIso f W s).hom.hom x) := by
  let U := nativeSameFFiniteCechStructureSlotOpen X s
  let V := nativeSameFFiniteCechStructureSlotOpen X t
  let Y := f ⁻¹ᵁ W
  let S := (U.ι ≫ f) ⁻¹ᵁ W
  let T := (V.ι ≫ f) ⁻¹ᵁ W
  let C := nativeSameFFiniteCechBaseCutSlotOpen f W s
  let D := nativeSameFFiniteCechBaseCutSlotOpen f W t
  let d : D ≤ C := nativeAtlasFiniteIntersection_subset (nativeSameFFiniteCechBaseCutCoverOpen f W) a
  let h : V ≤ U := nativeAtlasFiniteIntersection_subset (nativeSameFFiniteAffineOpen X) a
  let p := X.homOfLE h
  let g := nativeSameFFiniteCechStructureSlotToBase f s
  let k := nativeSameFFiniteCechStructureSlotToBase f t
  let e : p ≫ g = k := (Category.assoc p U.ι f).symm.trans
    (congrArg (fun j : (V : Scheme) ⟶ X => j ≫ f) (Scheme.homOfLE_ι X h))
  let hP : T ≤ p ⁻¹ᵁ S := (nativeSameFFiniteCechBaseCutOldFace_preimage f W a).le
  let hQ : D ≤ (𝟙 (Y : Scheme)) ⁻¹ᵁ C := d
  let eS := nativeSameFFiniteCechBaseCutSectionIso f W s
  let eT := nativeSameFFiniteCechBaseCutSectionIso f W t
  let w : T = (p ≫ g) ⁻¹ᵁ W := congrArg (fun j : (V : Scheme) ⟶ Spec R => j ⁻¹ᵁ W) e.symm
  have hr := nativeActualStructureDirectImageFactorMap_read g p k e W x
  change ((nativeSameFFiniteCechStructureBaseSlotRestriction f a).val.app (op W)).hom x =
    ((V : Scheme).presheaf.map (eqToHom w).op).hom ((p.app S).hom x) at hr
  have hw : (eqToHom w).op = (homOfLE hP).op := Subsingleton.elim _ _
  rw [hw] at hr
  have hr' : ((nativeSameFFiniteCechStructureBaseSlotRestriction f a).val.app (op W)).hom x =
      (p.appLE S T hP).hom x := hr
  have hid : Scheme.Hom.appLE (𝟙 (Y : Scheme)) C D hQ =
      (Y : Scheme).presheaf.map (homOfLE d).op := by
    change Scheme.Hom.app (𝟙 (Y : Scheme)) C ≫ (Y : Scheme).presheaf.map (homOfLE d).op = _
    rw [Scheme.id_app, Category.id_comp]
  have hsq : p.appLE S T hP ≫ eT.hom =
      eS.hom ≫ Scheme.Hom.appLE (𝟙 (Y : Scheme)) C D hQ :=
    nativeSameFCechCutSectionsOfOverIso_resLE_square p (𝟙 (Y : Scheme)) S T C D hP hQ
      (nativeSameFFiniteCechBaseCutSlotIso f W s) (nativeSameFFiniteCechBaseCutSlotIso f W t)
      (nativeSameFFiniteCechBaseCutSlotIso_face f W a)
  rw [hid] at hsq
  change eT.hom.hom (((nativeSameFFiniteCechStructureBaseSlotRestriction f a).val.app (op W)).hom x) =
    ((Y : Scheme).presheaf.map (homOfLE d).op).hom (eS.hom.hom x)
  exact (congrArg (fun z : Γ(V, T) => eT.hom.hom z) hr').trans
    (congrArg (fun j : Γ(U, S) ⟶ Γ(Y.toScheme, D) => j.hom x) hsq)

theorem nativeSameFFiniteCechBaseCutSectionIso_pushedFace_app (f : X ⟶ Spec R)
    (W : (Spec R).Opens) {s t : Finset (Fin (nativeSameFFiniteAffineSize X))} (a : s ⊆ t)
    (x : chartSections W ((nativeSameFActualModuleDirectImageFunctor f).obj
      (nativeSameFFiniteCechStructureSlot X s))) :
    let F := nativeSameFActualModuleDirectImageFunctor f
    let Y := f ⁻¹ᵁ W
    let C := nativeSameFFiniteCechBaseCutSlotOpen f W s
    let D := nativeSameFFiniteCechBaseCutSlotOpen f W t
    let d : D ≤ C := nativeAtlasFiniteIntersection_subset (nativeSameFFiniteCechBaseCutCoverOpen f W) a
    (nativeSameFFiniteCechBaseCutSectionIso f W t).hom.hom
        ((((F.map (nativeSameFFiniteCechStructureSlotRestriction X a)).val.app (op W))).hom x) =
      ((Y : Scheme).presheaf.map (homOfLE d).op).hom
        ((nativeSameFFiniteCechBaseCutSectionIso f W s).hom.hom x) := by
  let F := nativeSameFActualModuleDirectImageFunctor f
  let u := F.map (nativeSameFFiniteCechStructureSlotRestriction X a)
  let v := nativeSameFFiniteCechStructureBaseSlotRestriction f a
  let Y := f ⁻¹ᵁ W
  let V := nativeSameFFiniteCechStructureSlotOpen X t
  let T := (V.ι ≫ f) ⁻¹ᵁ W
  let C := nativeSameFFiniteCechBaseCutSlotOpen f W s
  let D := nativeSameFFiniteCechBaseCutSlotOpen f W t
  let d : D ≤ C := nativeAtlasFiniteIntersection_subset (nativeSameFFiniteCechBaseCutCoverOpen f W) a
  let jS := (nativeSameFFiniteCechStructureBaseSlotIso f s).hom
  let jT := (nativeSameFFiniteCechStructureBaseSlotIso f t).hom
  have hh := congrArg
    (fun z : F.obj (nativeSameFFiniteCechStructureSlot X s) ⟶ nativeSameFFiniteCechStructureBaseSlot f t =>
      (z.val.app (op W)).hom x)
    (nativeSameFFiniteCechStructureBaseSlotRestriction_comm f a)
  change (jT.val.app (op W)).hom ((u.val.app (op W)).hom x) =
    (v.val.app (op W)).hom ((jS.val.app (op W)).hom x) at hh
  have hs : (jS.val.app (op W)).hom x = x := nativeSameFFiniteCechStructureBaseSlotIso_app f s W x
  have ht : (jT.val.app (op W)).hom ((u.val.app (op W)).hom x) =
      (u.val.app (op W)).hom x := nativeSameFFiniteCechStructureBaseSlotIso_app f t W _
  have hu : (u.val.app (op W)).hom x = (v.val.app (op W)).hom x :=
    ht.symm.trans (hh.trans (congrArg (fun z => (v.val.app (op W)).hom z) hs))
  change (nativeSameFFiniteCechBaseCutSectionIso f W t).hom.hom ((u.val.app (op W)).hom x) =
    ((Y : Scheme).presheaf.map (homOfLE d).op).hom ((nativeSameFFiniteCechBaseCutSectionIso f W s).hom.hom x)
  exact (congrArg (fun z : Γ(V, T) => (nativeSameFFiniteCechBaseCutSectionIso f W t).hom.hom z) hu).trans
    (nativeSameFFiniteCechBaseCutSectionIso_face_app f W a x)

#print axioms nativeSameFFiniteCechBaseCutSectionIso_face_app
#print axioms nativeSameFFiniteCechBaseCutSectionIso_pushedFace_app
end HigherReconstruction.D5ActualAffine
end
