import HigherReconstruction.HR67SameFFiniteCechBaseCutCover

/-! The same cut cover of the actual inverse image of each base open.
The ordinary section maps on nested faces and on nested base opens
compose, and the two kinds of restriction commute. These are
unsigned structure-section identities for all supports, including
the supports of tuples with repeated entries. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}}

abbrev nativeSameFFiniteCechBaseCutFaceSectionMap (f : X ⟶ Spec R)
    (W : (Spec R).Opens) {s t : Finset (Fin (nativeSameFFiniteAffineSize X))}
    (a : s ⊆ t) :
    Γ((f ⁻¹ᵁ W).toScheme, nativeSameFFiniteCechBaseCutSlotOpen f W s) ⟶
      Γ((f ⁻¹ᵁ W).toScheme, nativeSameFFiniteCechBaseCutSlotOpen f W t) :=
  (f ⁻¹ᵁ W).toScheme.presheaf.map
    (homOfLE (nativeAtlasFiniteIntersection_subset
      (nativeSameFFiniteCechBaseCutCoverOpen f W) a)).op

abbrev nativeSameFFiniteCechBaseCutBaseSectionMap (f : X ⟶ Spec R)
    {W W' : (Spec R).Opens} (b : W' ≤ W)
    (s : Finset (Fin (nativeSameFFiniteAffineSize X))) :
    Γ((f ⁻¹ᵁ W).toScheme, nativeSameFFiniteCechBaseCutSlotOpen f W s) ⟶
      Γ((f ⁻¹ᵁ W').toScheme, nativeSameFFiniteCechBaseCutSlotOpen f W' s) :=
  Scheme.Hom.appLE (X.homOfLE (f.preimage_le_preimage_of_le b))
    (nativeSameFFiniteCechBaseCutSlotOpen f W s)
    (nativeSameFFiniteCechBaseCutSlotOpen f W' s)
    (nativeSameFFiniteCechBaseCutSlotOpen_preimage_change f b s).ge

theorem nativeSameFFiniteCechBaseCutFaceSectionMap_comp (f : X ⟶ Spec R)
    (W : (Spec R).Opens) {s t v : Finset (Fin (nativeSameFFiniteAffineSize X))}
    (a : s ⊆ t) (b : t ⊆ v) :
    nativeSameFFiniteCechBaseCutFaceSectionMap f W a ≫
      nativeSameFFiniteCechBaseCutFaceSectionMap f W b =
        nativeSameFFiniteCechBaseCutFaceSectionMap f W (a.trans b) := by
  let Y := (f ⁻¹ᵁ W).toScheme
  let C := nativeSameFFiniteCechBaseCutSlotOpen f W s
  let D := nativeSameFFiniteCechBaseCutSlotOpen f W t
  let E := nativeSameFFiniteCechBaseCutSlotOpen f W v
  let p : D ≤ C := nativeAtlasFiniteIntersection_subset (nativeSameFFiniteCechBaseCutCoverOpen f W) a
  let q : E ≤ D := nativeAtlasFiniteIntersection_subset (nativeSameFFiniteCechBaseCutCoverOpen f W) b
  let r : E ≤ C := q.trans p
  change Y.presheaf.map (homOfLE p).op ≫ Y.presheaf.map (homOfLE q).op =
    Y.presheaf.map (homOfLE r).op
  calc
    _ = Y.presheaf.map ((homOfLE p).op ≫ (homOfLE q).op) :=
      (Functor.map_comp Y.presheaf (homOfLE p).op (homOfLE q).op).symm
    _ = _ := congrArg (fun j : op C ⟶ op E => Y.presheaf.map j) (Subsingleton.elim _ _)

theorem nativeSameFFiniteCechBaseCutBaseSectionMap_comp (f : X ⟶ Spec R)
    {W W' W'' : (Spec R).Opens} (b : W' ≤ W) (c : W'' ≤ W')
    (s : Finset (Fin (nativeSameFFiniteAffineSize X))) :
    nativeSameFFiniteCechBaseCutBaseSectionMap f b s ≫
      nativeSameFFiniteCechBaseCutBaseSectionMap f c s =
        nativeSameFFiniteCechBaseCutBaseSectionMap f (c.trans b) s := by
  let Y := (f ⁻¹ᵁ W).toScheme
  let Z := (f ⁻¹ᵁ W'').toScheme
  let C := nativeSameFFiniteCechBaseCutSlotOpen f W s
  let D := nativeSameFFiniteCechBaseCutSlotOpen f W' s
  let E := nativeSameFFiniteCechBaseCutSlotOpen f W'' s
  let p := X.homOfLE (f.preimage_le_preimage_of_le b)
  let q := X.homOfLE (f.preimage_le_preimage_of_le c)
  let r := X.homOfLE (f.preimage_le_preimage_of_le (c.trans b))
  let hp : D ≤ p ⁻¹ᵁ C := (nativeSameFFiniteCechBaseCutSlotOpen_preimage_change f b s).ge
  let hq : E ≤ q ⁻¹ᵁ D := (nativeSameFFiniteCechBaseCutSlotOpen_preimage_change f c s).ge
  let hr : E ≤ r ⁻¹ᵁ C := (nativeSameFFiniteCechBaseCutSlotOpen_preimage_change f (c.trans b) s).ge
  have hcomp : q ≫ p = r :=
    Scheme.homOfLE_homOfLE X (f.preimage_le_preimage_of_le c) (f.preimage_le_preimage_of_le b)
  have hretag (z : Z ⟶ Y) (hz : z = r) (h : E ≤ z ⁻¹ᵁ C) :
      Scheme.Hom.appLE z C E h = Scheme.Hom.appLE r C E hr := by
    subst z
    rfl
  exact (Scheme.appLE_comp_appLE q p C D E hp hq).trans (hretag _ hcomp _)

theorem nativeSameFFiniteCechBaseCutSectionMap_face_base (f : X ⟶ Spec R)
    {W W' : (Spec R).Opens} (b : W' ≤ W)
    {s t : Finset (Fin (nativeSameFFiniteAffineSize X))} (a : s ⊆ t) :
    nativeSameFFiniteCechBaseCutFaceSectionMap f W a ≫
      nativeSameFFiniteCechBaseCutBaseSectionMap f b t =
        nativeSameFFiniteCechBaseCutBaseSectionMap f b s ≫
          nativeSameFFiniteCechBaseCutFaceSectionMap f W' a := by
  let C := nativeSameFFiniteCechBaseCutSlotOpen f W s
  let D := nativeSameFFiniteCechBaseCutSlotOpen f W t
  let C' := nativeSameFFiniteCechBaseCutSlotOpen f W' s
  let D' := nativeSameFFiniteCechBaseCutSlotOpen f W' t
  let d : D ≤ C := nativeAtlasFiniteIntersection_subset (nativeSameFFiniteCechBaseCutCoverOpen f W) a
  let d' : D' ≤ C' := nativeAtlasFiniteIntersection_subset (nativeSameFFiniteCechBaseCutCoverOpen f W') a
  let q := X.homOfLE (f.preimage_le_preimage_of_le b)
  let hc : C' ≤ q ⁻¹ᵁ C := (nativeSameFFiniteCechBaseCutSlotOpen_preimage_change f b s).ge
  let hd : D' ≤ q ⁻¹ᵁ D := (nativeSameFFiniteCechBaseCutSlotOpen_preimage_change f b t).ge
  exact (Scheme.Hom.map_appLE q hd (homOfLE d).op).trans
    (Scheme.Hom.appLE_map q hc (homOfLE d').op).symm

#print axioms nativeSameFFiniteCechBaseCutFaceSectionMap_comp
#print axioms nativeSameFFiniteCechBaseCutBaseSectionMap_comp
#print axioms nativeSameFFiniteCechBaseCutSectionMap_face_base
end HigherReconstruction.D5ActualAffine
end
