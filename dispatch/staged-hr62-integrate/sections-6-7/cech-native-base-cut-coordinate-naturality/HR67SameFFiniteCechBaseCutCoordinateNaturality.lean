import HigherReconstruction.HR67SameFFiniteCechBaseCutCoordinateAddEquiv

/-! Naturality of the actual ordinary product coordinates under
restriction of the base open. The old map is the native presheaf
restriction of the same pushed product. The new map uses each
literal cut-slot appLE, not a chosen new cover. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}}

abbrev nativeSameFFiniteCechBasePushedRestriction (f : X ⟶ Spec R)
    {W W' : (Spec R).Opens} (b : W' ≤ W) (n : ℕ) :
    chartSections W ((nativeSameFActualModuleDirectImageFunctor f).obj
      (nativeSameFFiniteStructureCechSheafCochains X n)) →+
    chartSections W' ((nativeSameFActualModuleDirectImageFunctor f).obj
      (nativeSameFFiniteStructureCechSheafCochains X n)) :=
  (((nativeSameFActualModuleDirectImageFunctor f).obj
    (nativeSameFFiniteStructureCechSheafCochains X n)).val.presheaf.map (homOfLE b).op).hom

def nativeSameFFiniteCechBaseCutTuplesRestriction (f : X ⟶ Spec R)
    {W W' : (Spec R).Opens} (b : W' ≤ W) (n : ℕ) :
    ((q : Intersection (nativeSameFFiniteAffineSize X) n) →
      Γ((f ⁻¹ᵁ W).toScheme, nativeSameFFiniteCechBaseCutSlotOpen f W q.val)) →+
    ((q : Intersection (nativeSameFFiniteAffineSize X) n) →
      Γ((f ⁻¹ᵁ W').toScheme, nativeSameFFiniteCechBaseCutSlotOpen f W' q.val)) where
  toFun x q := (nativeSameFFiniteCechBaseCutBaseSectionMap f b q.val).hom (x q)
  map_zero' := by
    funext q
    exact (nativeSameFFiniteCechBaseCutBaseSectionMap f b q.val).hom.map_zero
  map_add' x y := by
    funext q
    exact (nativeSameFFiniteCechBaseCutBaseSectionMap f b q.val).hom.map_add (x q) (y q)

theorem nativeSameFFiniteCechBasePushedSlotRestriction_read (f : X ⟶ Spec R)
    {W W' : (Spec R).Opens} (b : W' ≤ W) (s : Finset (Fin (nativeSameFFiniteAffineSize X)))
    (x : chartSections W ((nativeSameFActualModuleDirectImageFunctor f).obj
      (nativeSameFFiniteCechStructureSlot X s))) :
    let U := nativeSameFFiniteCechStructureSlotOpen X s
    let S := (U.ι ≫ f) ⁻¹ᵁ W
    let T := (U.ι ≫ f) ⁻¹ᵁ W'
    let h : T ≤ S := (U.ι ≫ f).preimage_le_preimage_of_le b
    (((nativeSameFActualModuleDirectImageFunctor f).obj
        (nativeSameFFiniteCechStructureSlot X s)).val.presheaf.map (homOfLE b).op).hom x =
      ((U : Scheme).presheaf.map (homOfLE h).op).hom x := by
  let U := nativeSameFFiniteCechStructureSlotOpen X s
  let S := (U.ι ≫ f) ⁻¹ᵁ W
  let T := (U.ι ≫ f) ⁻¹ᵁ W'
  let h : T ≤ S := (U.ι ≫ f).preimage_le_preimage_of_le b
  let G := (TopologicalSpace.Opens.map f.base).op
  let H := (TopologicalSpace.Opens.map U.ι.base).op
  let m : op S ⟶ op T := H.map (G.map (homOfLE b).op)
  change ((U : Scheme).presheaf.map m).hom x =
    ((U : Scheme).presheaf.map (homOfLE h).op).hom x
  exact congrArg (fun z : op S ⟶ op T => ((U : Scheme).presheaf.map z).hom x)
    (Subsingleton.elim _ _)

theorem nativeSameFFiniteCechBaseCutCoordinatesAddEquiv_restrict (f : X ⟶ Spec R)
    {W W' : (Spec R).Opens} (b : W' ≤ W) (n : ℕ)
    (x : chartSections W ((nativeSameFActualModuleDirectImageFunctor f).obj
      (nativeSameFFiniteStructureCechSheafCochains X n))) :
    nativeSameFFiniteCechBaseCutCoordinatesAddEquiv f W' n
        (nativeSameFFiniteCechBasePushedRestriction f b n x) =
      nativeSameFFiniteCechBaseCutTuplesRestriction f b n
        (nativeSameFFiniteCechBaseCutCoordinatesAddEquiv f W n x) := by
  simp only [nativeSameFFiniteCechBaseCutCoordinatesAddEquiv_apply]
  funext q
  let F := nativeSameFActualModuleDirectImageFunctor f
  let N := F.obj (nativeSameFFiniteCechStructureSlot X q.val)
  let P := F.map (nativeSameFFiniteStructureCechSheafProj X n q)
  let U := nativeSameFFiniteCechStructureSlotOpen X q.val
  let S := (U.ι ≫ f) ⁻¹ᵁ W
  let T := (U.ι ≫ f) ⁻¹ᵁ W'
  let Y' := (f ⁻¹ᵁ W').toScheme
  let C' := nativeSameFFiniteCechBaseCutSlotOpen f W' q.val
  let z : Γ(U, S) := (P.val.app (op W)).hom x
  let e' := nativeSameFFiniteCechBaseCutSectionIso f W' q.val
  have hn := PresheafOfModules.naturality_apply P.val (homOfLE b).op x
  change (P.val.app (op W')).hom (nativeSameFFiniteCechBasePushedRestriction f b n x) =
    (N.val.presheaf.map (homOfLE b).op).hom z at hn
  have ho := nativeSameFFiniteCechBasePushedSlotRestriction_read f b q.val z
  have hc := congrArg (fun j : Γ(U, S) ⟶ Γ(Y', C') => j.hom z)
    (nativeSameFFiniteCechBaseCutSectionIso_base_restriction f b q.val)
  exact (congrArg (fun v : Γ(U, T) => e'.hom.hom v) (hn.trans ho)).trans hc

theorem nativeSameFFiniteCechBaseCutCoordinatesAddEquiv_symm_restrict (f : X ⟶ Spec R)
    {W W' : (Spec R).Opens} (b : W' ≤ W) (n : ℕ)
    (z : (q : Intersection (nativeSameFFiniteAffineSize X) n) →
      Γ((f ⁻¹ᵁ W).toScheme, nativeSameFFiniteCechBaseCutSlotOpen f W q.val)) :
    (nativeSameFFiniteCechBaseCutCoordinatesAddEquiv f W' n).symm
        (nativeSameFFiniteCechBaseCutTuplesRestriction f b n z) =
      nativeSameFFiniteCechBasePushedRestriction f b n
        ((nativeSameFFiniteCechBaseCutCoordinatesAddEquiv f W n).symm z) := by
  apply (nativeSameFFiniteCechBaseCutCoordinatesAddEquiv f W' n).injective
  rw [AddEquiv.apply_symm_apply, nativeSameFFiniteCechBaseCutCoordinatesAddEquiv_restrict,
    AddEquiv.apply_symm_apply]

#print axioms nativeSameFFiniteCechBasePushedSlotRestriction_read
#print axioms nativeSameFFiniteCechBaseCutCoordinatesAddEquiv_restrict
#print axioms nativeSameFFiniteCechBaseCutCoordinatesAddEquiv_symm_restrict
end HigherReconstruction.D5ActualAffine
end
