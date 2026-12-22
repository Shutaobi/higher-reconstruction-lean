import HigherReconstruction.HR67SameFFiniteCechBaseCutSectionCoherence
import HigherReconstruction.HR67SameFFiniteCechBaseCutSectionBaseRestriction
import HigherReconstruction.HR67SameFFiniteCechBaseCutSectionFaceEvaluation

/-! A mixed path through the actual preimage section comparison.
An original pushed face at W followed by restriction to W' is
read on the cut cover as restriction to W' followed by its actual
face at W'. This is an equality on every original section. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}}

theorem nativeSameFFiniteCechBaseCutSectionIso_pushedFace_base
    (f : X ⟶ Spec R) {W W' : (Spec R).Opens} (b : W' ≤ W)
    {s t : Finset (Fin (nativeSameFFiniteAffineSize X))} (a : s ⊆ t)
    (x : chartSections W ((nativeSameFActualModuleDirectImageFunctor f).obj
      (nativeSameFFiniteCechStructureSlot X s))) :
    let F := nativeSameFActualModuleDirectImageFunctor f
    let M := nativeSameFFiniteCechStructureSlotOpen X t
    let S := (M.ι ≫ f) ⁻¹ᵁ W
    let T := (M.ι ≫ f) ⁻¹ᵁ W'
    let h : T ≤ S := (M.ι ≫ f).preimage_le_preimage_of_le b
    (nativeSameFFiniteCechBaseCutSectionIso f W' t).hom.hom
      (((M : Scheme).presheaf.map (homOfLE h).op).hom
        (((F.map (nativeSameFFiniteCechStructureSlotRestriction X a)).val.app (op W)).hom x)) =
      (nativeSameFFiniteCechBaseCutFaceSectionMap f W' a).hom
        ((nativeSameFFiniteCechBaseCutBaseSectionMap f b s).hom
          ((nativeSameFFiniteCechBaseCutSectionIso f W s).hom.hom x)) := by
  let F := nativeSameFActualModuleDirectImageFunctor f
  let M := nativeSameFFiniteCechStructureSlotOpen X t
  let S := (M.ι ≫ f) ⁻¹ᵁ W
  let T := (M.ι ≫ f) ⁻¹ᵁ W'
  let Y := (f ⁻¹ᵁ W).toScheme
  let Y' := (f ⁻¹ᵁ W').toScheme
  let C := nativeSameFFiniteCechBaseCutSlotOpen f W s
  let D := nativeSameFFiniteCechBaseCutSlotOpen f W t
  let D' := nativeSameFFiniteCechBaseCutSlotOpen f W' t
  let h : T ≤ S := (M.ι ≫ f).preimage_le_preimage_of_le b
  let y : Γ(M, S) :=
    (((F.map (nativeSameFFiniteCechStructureSlotRestriction X a)).val.app (op W)).hom x)
  let eS := nativeSameFFiniteCechBaseCutSectionIso f W s
  let eT := nativeSameFFiniteCechBaseCutSectionIso f W t
  let eT' := nativeSameFFiniteCechBaseCutSectionIso f W' t
  have hb : eT'.hom.hom (((M : Scheme).presheaf.map (homOfLE h).op).hom y) =
      (nativeSameFFiniteCechBaseCutBaseSectionMap f b t).hom (eT.hom.hom y) :=
    congrArg (fun j : Γ(M, S) ⟶ Γ(Y', D') => j.hom y)
      (nativeSameFFiniteCechBaseCutSectionIso_base_restriction f b t)
  have hf : eT.hom.hom y =
      (nativeSameFFiniteCechBaseCutFaceSectionMap f W a).hom (eS.hom.hom x) :=
    nativeSameFFiniteCechBaseCutSectionIso_pushedFace_app f W a x
  have hm :
      (nativeSameFFiniteCechBaseCutBaseSectionMap f b t).hom
        ((nativeSameFFiniteCechBaseCutFaceSectionMap f W a).hom (eS.hom.hom x)) =
      (nativeSameFFiniteCechBaseCutFaceSectionMap f W' a).hom
        ((nativeSameFFiniteCechBaseCutBaseSectionMap f b s).hom (eS.hom.hom x)) :=
    congrArg (fun j : Γ(Y, C) ⟶ Γ(Y', D') => j.hom (eS.hom.hom x))
      (nativeSameFFiniteCechBaseCutSectionMap_face_base f b a)
  exact hb.trans ((congrArg
    (fun z : Γ(Y, D) => (nativeSameFFiniteCechBaseCutBaseSectionMap f b t).hom z) hf).trans hm)

#print axioms nativeSameFFiniteCechBaseCutSectionIso_pushedFace_base
end HigherReconstruction.D5ActualAffine
end
