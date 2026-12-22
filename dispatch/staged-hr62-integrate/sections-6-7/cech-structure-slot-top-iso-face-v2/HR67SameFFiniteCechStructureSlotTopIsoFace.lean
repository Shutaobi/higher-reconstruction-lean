import HigherReconstruction.HR67SameFFiniteCechStructureSlotTopIsoScheme

/-! Actual naturality of the chosen top-section isomorphisms, on
arbitrary sections of a face slot (not only a section originating
globally on X). The actual factor map becomes the top pullback
along the same inclusion of the original two intersection opens. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable (X : Scheme.{u}) [CompactSpace X]
  {s t : Finset (Fin (nativeSameFFiniteAffineSize X))} (a : s ⊆ t)

theorem nativeSameFFiniteCechStructureSlotRestriction_top_app
    (x : chartSections (⊤ : X.Opens) (nativeSameFFiniteCechStructureSlot X s)) :
    let U := nativeSameFFiniteCechStructureSlotOpen X s
    let V := nativeSameFFiniteCechStructureSlotOpen X t
    let h : V ≤ U := nativeAtlasFiniteIntersection_subset (nativeSameFFiniteAffineOpen X) a
    ((nativeSameFFiniteCechStructureSlotRestriction X a).val.app (op (⊤ : X.Opens))).hom x =
      (X.homOfLE h).appTop.hom x := by
  let U := nativeSameFFiniteCechStructureSlotOpen X s
  let V := nativeSameFFiniteCechStructureSlotOpen X t
  let h : V ≤ U := nativeAtlasFiniteIntersection_subset (nativeSameFFiniteAffineOpen X) a
  let p := X.homOfLE h
  let e : p ≫ U.ι = V.ι := Scheme.homOfLE_ι X h
  let w : V.ι ⁻¹ᵁ (⊤ : X.Opens) = (p ≫ U.ι) ⁻¹ᵁ (⊤ : X.Opens) :=
    congrArg (fun j : (V : Scheme) ⟶ X => j ⁻¹ᵁ (⊤ : X.Opens)) e.symm
  have hr := nativeActualStructureDirectImageFactorMap_read U.ι p V.ι e (⊤ : X.Opens) x
  change ((nativeSameFFiniteCechStructureSlotRestriction X a).val.app (op (⊤ : X.Opens))).hom x =
    ((V : Scheme).presheaf.map (eqToHom w).op).hom (p.appTop.hom x) at hr
  have hw : (eqToHom w).op = 𝟙 (op (⊤ : (V : Scheme).Opens)) := Subsingleton.elim _ _
  have hm : (V : Scheme).presheaf.map (𝟙 (op (⊤ : (V : Scheme).Opens))) =
      𝟙 (Γ(V, ⊤)) :=
    (V : Scheme).presheaf.map_id (op (⊤ : (V : Scheme).Opens))
  rw [hw] at hr
  have ht : ((V : Scheme).presheaf.map (𝟙 (op (⊤ : (V : Scheme).Opens)))).hom
        (p.appTop.hom x) = p.appTop.hom x :=
    DFunLike.congr_fun (congrArg (fun k : Γ(V, ⊤) ⟶ Γ(V, ⊤) => k.hom) hm)
      (p.appTop.hom x)
  exact hr.trans ht

theorem nativeSameFFiniteCechStructureSlotTopIso_face
    (x : chartSections (⊤ : X.Opens) (nativeSameFFiniteCechStructureSlot X s)) :
    let U := nativeSameFFiniteCechStructureSlotOpen X s
    let V := nativeSameFFiniteCechStructureSlotOpen X t
    let h : V ≤ U := nativeAtlasFiniteIntersection_subset (nativeSameFFiniteAffineOpen X) a
    (nativeSameFFiniteCechStructureSlotTopIso X t).hom.hom
        (((nativeSameFFiniteCechStructureSlotRestriction X a).val.app (op (⊤ : X.Opens))).hom x) =
      nativeActualSectionsRestriction U V h (nativeStructureModule X)
        ((nativeSameFFiniteCechStructureSlotTopIso X s).hom.hom x) := by
  let U := nativeSameFFiniteCechStructureSlotOpen X s
  let V := nativeSameFFiniteCechStructureSlotOpen X t
  let h : V ≤ U := nativeAtlasFiniteIntersection_subset (nativeSameFFiniteAffineOpen X) a
  let p := X.homOfLE h
  let r := nativeSameFFiniteCechStructureSlotRestriction X a
  let b : Γ(X, U) ⟶ Γ(X, V) := X.presheaf.map (homOfLE h).op
  let gU := (nativeSameFFiniteCechStructureSlotTopIso X s).hom
  let gV := (nativeSameFFiniteCechStructureSlotTopIso X t).hom
  have hU : gU = U.topIso.hom := nativeSameFFiniteCechStructureSlotTopIso_scheme_hom X s
  have hV : gV = V.topIso.hom := nativeSameFFiniteCechStructureSlotTopIso_scheme_hom X t
  have hs : p.appTop ≫ gV = gU ≫ b := by
    rw [hU, hV]
    exact (Scheme.restrictFunctorΓ (X := X)).hom.naturality (homOfLE h).op
  have hr : (r.val.app (op (⊤ : X.Opens))).hom x = p.appTop.hom x :=
    nativeSameFFiniteCechStructureSlotRestriction_top_app X a x
  change gV.hom ((r.val.app (op (⊤ : X.Opens))).hom x) = b.hom (gU.hom x)
  exact (congrArg (fun y : Γ(V, ⊤) => gV.hom y) hr).trans
    (DFunLike.congr_fun (congrArg (fun m : Γ(U, ⊤) ⟶ Γ(X, V) => m.hom) hs) x)

#print axioms nativeSameFFiniteCechStructureSlotRestriction_top_app
#print axioms nativeSameFFiniteCechStructureSlotTopIso_face
end HigherReconstruction.D5ActualAffine
end
