import HigherReconstruction.HR67SameFFiniteCechPushedToCompositeSlotProduct
import HigherReconstruction.HR67SameFActualModuleDirectImageEvalRestrict
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Limits

/-! The original map from the pushed Čech product to the product of
its actual composite slots is an isomorphism. The pushed original
product cone is tested on each base open and evaluation in presheaves
jointly reflects the limit. Its forward map is the checked 10288
map, not an arbitrary product isomorphism. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}}

private theorem originalCechPush_preservesChosenProduct (f : X ⟶ Spec R) (n : ℕ) :
    PreservesLimit (Discrete.functor (nativeSameFFiniteStructureCechSheafFamily X n))
      (nativeSameFActualModuleDirectImageFunctor f) := by
  let F := nativeSameFActualModuleDirectImageFunctor f
  let D := Discrete.functor (nativeSameFFiniteStructureCechSheafFamily X n)
  let C := limit.cone D
  let U := SheafOfModules.forget.{u} (Spec R).ringCatSheaf
  have hC : IsLimit C := limit.isLimit D
  have hP : IsLimit (U.mapCone (F.mapCone C)) := by
    refine PresheafOfModules.evaluationJointlyReflectsLimits ((D ⋙ F) ⋙ U)
      (U.mapCone (F.mapCone C)) ?_
    intro W
    let E := SheafOfModules.evaluation (Spec R).ringCatSheaf W
    let A := SheafOfModules.evaluation X.ringCatSheaf (op (f ⁻¹ᵁ W.unop))
    let L := ModuleCat.restrictScalars.{u} (f.app W.unop).hom
    letI : PreservesLimit D A :=
      inferInstanceAs (PreservesLimit D
        (SheafOfModules.evaluation X.ringCatSheaf (op (f ⁻¹ᵁ W.unop))))
    letI : PreservesLimit (D ⋙ A) L :=
      inferInstanceAs (PreservesLimit (D ⋙ A)
        (ModuleCat.restrictScalars.{u} (f.app W.unop).hom))
    letI : PreservesLimit D (A ⋙ L) := inferInstance
    have e : F ⋙ E ≅ A ⋙ L := nativeSameFActualModuleDirectImage_evalRestrictIso f W.unop
    letI : PreservesLimit D (F ⋙ E) := preservesLimit_of_natIso D e.symm
    change IsLimit ((F ⋙ E).mapCone C)
    exact isLimitOfPreserves (F ⋙ E) hC
  letI : ReflectsLimit (D ⋙ F) U := reflectsLimit_of_reflectsIsomorphisms (D ⋙ F) U
  exact preservesLimit_of_preserves_limit_cone hC (isLimitOfReflects U hP)

def nativeSameFFiniteCechPushedCompositeSlotProductIso (f : X ⟶ Spec R) (n : ℕ) :
    (nativeSameFActualModuleDirectImageFunctor f).obj
        (nativeSameFFiniteStructureCechSheafCochains X n) ≅
      ∏ᶜ (nativeSameFFiniteCechCompositeSlotFamily f n) := by
  let F := nativeSameFActualModuleDirectImageFunctor f
  let A := nativeSameFFiniteStructureCechSheafFamily X n
  letI : PreservesLimit (Discrete.functor A) F := originalCechPush_preservesChosenProduct f n
  exact PreservesProduct.iso F A ≪≫
    Pi.mapIso (fun s => nativeSameFFiniteCechStructureBaseSlotIso f s.val)

theorem nativeSameFFiniteCechPushedCompositeSlotProductIso_hom (f : X ⟶ Spec R) (n : ℕ) :
    (nativeSameFFiniteCechPushedCompositeSlotProductIso f n).hom =
      nativeSameFFiniteCechPushedToCompositeSlotProduct f n := by
  let F := nativeSameFActualModuleDirectImageFunctor f
  let A := nativeSameFFiniteStructureCechSheafFamily X n
  let B := nativeSameFFiniteCechCompositeSlotFamily f n
  letI : PreservesLimit (Discrete.functor A) F := originalCechPush_preservesChosenProduct f n
  let e := PreservesProduct.iso F A
  let q : (∏ᶜ fun s => F.obj (A s)) ≅ ∏ᶜ B :=
    Pi.mapIso (fun s => nativeSameFFiniteCechStructureBaseSlotIso f s.val)
  apply Pi.hom_ext
  intro s
  change (e.hom ≫ q.hom) ≫ Pi.π B s = nativeSameFFiniteCechPushedToCompositeSlotProduct f n ≫ Pi.π B s
  have hq : q.hom ≫ Pi.π B s =
      Pi.π (fun i => F.obj (A i)) s ≫ (nativeSameFFiniteCechStructureBaseSlotIso f s.val).hom := by
    let t : Discrete.functor (fun i => F.obj (A i)) ⟶ Discrete.functor B :=
      Discrete.natTrans fun i => (nativeSameFFiniteCechStructureBaseSlotIso f i.as.val).hom
    exact limMap_π t (Discrete.mk s)
  have he : e.hom ≫ Pi.π (fun i => F.obj (A i)) s =
      F.map (nativeSameFFiniteStructureCechSheafProj X n s) := by
    rw [PreservesProduct.iso_hom]
    exact piComparison_comp_π F A s
  calc
    _ = e.hom ≫ (q.hom ≫ Pi.π B s) := Category.assoc _ _ _
    _ = e.hom ≫ (Pi.π (fun i => F.obj (A i)) s ≫
        (nativeSameFFiniteCechStructureBaseSlotIso f s.val).hom) := congrArg (fun g => e.hom ≫ g) hq
    _ = (e.hom ≫ Pi.π (fun i => F.obj (A i)) s) ≫
        (nativeSameFFiniteCechStructureBaseSlotIso f s.val).hom := (Category.assoc _ _ _).symm
    _ = F.map (nativeSameFFiniteStructureCechSheafProj X n s) ≫
        (nativeSameFFiniteCechStructureBaseSlotIso f s.val).hom :=
      congrArg (fun g => g ≫ (nativeSameFFiniteCechStructureBaseSlotIso f s.val).hom) he
    _ = _ := (nativeSameFFiniteCechPushedToCompositeSlotProduct_proj f n s).symm

#print axioms nativeSameFFiniteCechPushedCompositeSlotProductIso
#print axioms nativeSameFFiniteCechPushedCompositeSlotProductIso_hom
end HigherReconstruction.D5ActualAffine
end
