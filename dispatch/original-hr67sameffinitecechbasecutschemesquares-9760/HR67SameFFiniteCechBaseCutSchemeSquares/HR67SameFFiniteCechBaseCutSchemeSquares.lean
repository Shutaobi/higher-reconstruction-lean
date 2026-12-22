import HigherReconstruction.HR67SameFFiniteCechBaseCutAffineApplicability

/-! The comparison of the original inverse-image scheme and the cut
cover's intersection is natural on any face, and on every actual
base-open restriction. Both equalities are detected by the same
open immersion into X; no new cover or slot is chosen. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}}

theorem nativeSameFFiniteCechBaseCutOldFace_preimage
    (f : X ⟶ Spec R) (W : (Spec R).Opens)
    {s t : Finset (Fin (nativeSameFFiniteAffineSize X))} (a : s ⊆ t) :
    let U := nativeSameFFiniteCechStructureSlotOpen X s
    let V := nativeSameFFiniteCechStructureSlotOpen X t
    let h : V ≤ U := nativeAtlasFiniteIntersection_subset (nativeSameFFiniteAffineOpen X) a
    ((V.ι ≫ f) ⁻¹ᵁ W) = (X.homOfLE h) ⁻¹ᵁ ((U.ι ≫ f) ⁻¹ᵁ W) := by
  let U := nativeSameFFiniteCechStructureSlotOpen X s
  let V := nativeSameFFiniteCechStructureSlotOpen X t
  let h : V ≤ U := nativeAtlasFiniteIntersection_subset (nativeSameFFiniteAffineOpen X) a
  exact congrArg (fun j : (V : Scheme) ⟶ X => j ⁻¹ᵁ (f ⁻¹ᵁ W))
    (Scheme.homOfLE_ι X h).symm

theorem nativeSameFFiniteCechBaseCutSlotIso_face (f : X ⟶ Spec R) (W : (Spec R).Opens)
    {s t : Finset (Fin (nativeSameFFiniteAffineSize X))} (a : s ⊆ t) :
    let U := nativeSameFFiniteCechStructureSlotOpen X s
    let V := nativeSameFFiniteCechStructureSlotOpen X t
    let Y := f ⁻¹ᵁ W
    let S := (U.ι ≫ f) ⁻¹ᵁ W
    let T := (V.ι ≫ f) ⁻¹ᵁ W
    let C := nativeSameFFiniteCechBaseCutSlotOpen f W s
    let D := nativeSameFFiniteCechBaseCutSlotOpen f W t
    let h : V ≤ U := nativeAtlasFiniteIntersection_subset (nativeSameFFiniteAffineOpen X) a
    let hP : T ≤ (X.homOfLE h) ⁻¹ᵁ S := (nativeSameFFiniteCechBaseCutOldFace_preimage f W a).le
    let hQ : D ≤ (𝟙 (Y : Scheme)) ⁻¹ᵁ C :=
      nativeAtlasFiniteIntersection_subset (nativeSameFFiniteCechBaseCutCoverOpen f W) a
    (X.homOfLE h).resLE S T hP ≫ (nativeSameFFiniteCechBaseCutSlotIso f W s).hom =
      (nativeSameFFiniteCechBaseCutSlotIso f W t).hom ≫
        Scheme.Hom.resLE (𝟙 (Y : Scheme)) C D hQ := by
  let U := nativeSameFFiniteCechStructureSlotOpen X s
  let V := nativeSameFFiniteCechStructureSlotOpen X t
  let Y := f ⁻¹ᵁ W
  let S := (U.ι ≫ f) ⁻¹ᵁ W
  let T := (V.ι ≫ f) ⁻¹ᵁ W
  let C := nativeSameFFiniteCechBaseCutSlotOpen f W s
  let D := nativeSameFFiniteCechBaseCutSlotOpen f W t
  let h : V ≤ U := nativeAtlasFiniteIntersection_subset (nativeSameFFiniteAffineOpen X) a
  let p := X.homOfLE h
  let hP : T ≤ p ⁻¹ᵁ S := (nativeSameFFiniteCechBaseCutOldFace_preimage f W a).le
  let hQ : D ≤ (𝟙 (Y : Scheme)) ⁻¹ᵁ C :=
    nativeAtlasFiniteIntersection_subset (nativeSameFFiniteCechBaseCutCoverOpen f W) a
  let P := p.resLE S T hP
  let Q := Scheme.Hom.resLE (𝟙 (Y : Scheme)) C D hQ
  let eS := nativeSameFFiniteCechBaseCutSlotIso f W s
  let eT := nativeSameFFiniteCechBaseCutSlotIso f W t
  have hs : eS.hom ≫ C.ι ≫ Y.ι = S.ι ≫ U.ι :=
    nativeSameFFiniteCechBaseCutSlotIso_overX f W s
  have ht : eT.hom ≫ D.ι ≫ Y.ι = T.ι ≫ V.ι :=
    nativeSameFFiniteCechBaseCutSlotIso_overX f W t
  have hp : P ≫ S.ι ≫ U.ι = T.ι ≫ V.ι := by
    rw [Scheme.Hom.resLE_comp_ι_assoc, Scheme.homOfLE_ι]
  have hq : Q ≫ C.ι = D.ι := by
    simpa only [Category.comp_id] using Scheme.Hom.resLE_comp_ι (𝟙 (Y : Scheme)) hQ
  change P ≫ eS.hom = eT.hom ≫ Q
  apply (cancel_mono (C.ι ≫ Y.ι)).mp
  calc
    _ = P ≫ (eS.hom ≫ C.ι ≫ Y.ι) := Category.assoc _ _ _
    _ = P ≫ (S.ι ≫ U.ι) := congrArg (fun k => P ≫ k) hs
    _ = T.ι ≫ V.ι := hp
    _ = eT.hom ≫ (D.ι ≫ Y.ι) := ht.symm
    _ = eT.hom ≫ ((Q ≫ C.ι) ≫ Y.ι) :=
      congrArg (fun k => eT.hom ≫ (k ≫ Y.ι)) hq.symm
    _ = _ := by simp only [Category.assoc]

theorem nativeSameFFiniteCechBaseCutSlotIso_base (f : X ⟶ Spec R)
    {W W' : (Spec R).Opens} (a : W' ≤ W) (s : Finset (Fin (nativeSameFFiniteAffineSize X))) :
    let U := nativeSameFFiniteCechStructureSlotOpen X s
    let S := (U.ι ≫ f) ⁻¹ᵁ W
    let T := (U.ι ≫ f) ⁻¹ᵁ W'
    let C := nativeSameFFiniteCechBaseCutSlotOpen f W s
    let D := nativeSameFFiniteCechBaseCutSlotOpen f W' s
    let q := X.homOfLE (f.preimage_le_preimage_of_le a)
    let hP : T ≤ (𝟙 (U : Scheme)) ⁻¹ᵁ S := (U.ι ≫ f).preimage_le_preimage_of_le a
    let hQ : D ≤ q ⁻¹ᵁ C := (nativeSameFFiniteCechBaseCutSlotOpen_preimage_change f a s).ge
    Scheme.Hom.resLE (𝟙 (U : Scheme)) S T hP ≫ (nativeSameFFiniteCechBaseCutSlotIso f W s).hom =
      (nativeSameFFiniteCechBaseCutSlotIso f W' s).hom ≫ q.resLE C D hQ := by
  let U := nativeSameFFiniteCechStructureSlotOpen X s
  let Y := f ⁻¹ᵁ W
  let Y' := f ⁻¹ᵁ W'
  let S := (U.ι ≫ f) ⁻¹ᵁ W
  let T := (U.ι ≫ f) ⁻¹ᵁ W'
  let C := nativeSameFFiniteCechBaseCutSlotOpen f W s
  let D := nativeSameFFiniteCechBaseCutSlotOpen f W' s
  let h : Y' ≤ Y := f.preimage_le_preimage_of_le a
  let q := X.homOfLE h
  let hP : T ≤ (𝟙 (U : Scheme)) ⁻¹ᵁ S := (U.ι ≫ f).preimage_le_preimage_of_le a
  let hQ : D ≤ q ⁻¹ᵁ C := (nativeSameFFiniteCechBaseCutSlotOpen_preimage_change f a s).ge
  let P := Scheme.Hom.resLE (𝟙 (U : Scheme)) S T hP
  let Q := q.resLE C D hQ
  let eS := nativeSameFFiniteCechBaseCutSlotIso f W s
  let eT := nativeSameFFiniteCechBaseCutSlotIso f W' s
  have hs : eS.hom ≫ C.ι ≫ Y.ι = S.ι ≫ U.ι :=
    nativeSameFFiniteCechBaseCutSlotIso_overX f W s
  have ht : eT.hom ≫ D.ι ≫ Y'.ι = T.ι ≫ U.ι :=
    nativeSameFFiniteCechBaseCutSlotIso_overX f W' s
  have hp : P ≫ S.ι = T.ι := by
    simpa only [Category.comp_id] using Scheme.Hom.resLE_comp_ι (𝟙 (U : Scheme)) hP
  have hq : Q ≫ C.ι ≫ Y.ι = D.ι ≫ Y'.ι := by
    rw [Scheme.Hom.resLE_comp_ι_assoc, Scheme.homOfLE_ι]
  change P ≫ eS.hom = eT.hom ≫ Q
  apply (cancel_mono (C.ι ≫ Y.ι)).mp
  calc
    _ = P ≫ (eS.hom ≫ C.ι ≫ Y.ι) := Category.assoc _ _ _
    _ = P ≫ (S.ι ≫ U.ι) := congrArg (fun k => P ≫ k) hs
    _ = (P ≫ S.ι) ≫ U.ι := (Category.assoc _ _ _).symm
    _ = T.ι ≫ U.ι := congrArg (fun k => k ≫ U.ι) hp
    _ = eT.hom ≫ (D.ι ≫ Y'.ι) := ht.symm
    _ = eT.hom ≫ (Q ≫ C.ι ≫ Y.ι) := congrArg (fun k => eT.hom ≫ k) hq.symm
    _ = _ := by simp only [Category.assoc]

#print axioms nativeSameFFiniteCechBaseCutOldFace_preimage
#print axioms nativeSameFFiniteCechBaseCutSlotIso_face
#print axioms nativeSameFFiniteCechBaseCutSlotIso_base
end HigherReconstruction.D5ActualAffine
end
