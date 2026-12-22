import HigherReconstruction.HR67SameFFiniteCechStructureSlotComposition
import HigherReconstruction.HR67SameFActualModuleDirectImageFunctor
import HigherReconstruction.HR67SameFActualModuleDirectImageCompositeIso

/-! The two ordinary direct images of each literal original Čech slot
agree with direct image along the exact chart composite to the original
base. This agrees with the literal face restrictions as actual sheaf
morphisms, not just with their reads at the top open. No derived
acyclicity is asserted. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}}

abbrev nativeSameFFiniteCechStructureSlotToBase (f : X ⟶ Spec R)
    (s : Finset (Fin (nativeSameFFiniteAffineSize X))) :
    (nativeSameFFiniteCechStructureSlotOpen X s : Scheme) ⟶ Spec R :=
  (nativeSameFFiniteCechStructureSlotOpen X s).ι ≫ f

abbrev nativeSameFFiniteCechStructureBaseSlot (f : X ⟶ Spec R)
    (s : Finset (Fin (nativeSameFFiniteAffineSize X))) : (Spec R).Modules :=
  nativeActualModuleDirectImage (nativeSameFFiniteCechStructureSlotToBase f s)
    (nativeStructureModule (nativeSameFFiniteCechStructureSlotOpen X s : Scheme))

def nativeSameFFiniteCechStructureBaseSlotIso (f : X ⟶ Spec R)
    (s : Finset (Fin (nativeSameFFiniteAffineSize X))) :
    (nativeSameFActualModuleDirectImageFunctor f).obj
        (nativeSameFFiniteCechStructureSlot X s) ≅
      nativeSameFFiniteCechStructureBaseSlot f s :=
  let U := nativeSameFFiniteCechStructureSlotOpen X s
  (nativeSameFActualModuleDirectImageCompositeIso f U.ι
    (nativeStructureModule (U : Scheme))).symm

theorem nativeSameFFiniteCechStructureBaseSlotIso_app
    (f : X ⟶ Spec R) (s : Finset (Fin (nativeSameFFiniteAffineSize X))) (W : (Spec R).Opens) :
    let U := nativeSameFFiniteCechStructureSlotOpen X s
    ∀ z : chartSections (U.ι ⁻¹ᵁ (f ⁻¹ᵁ W)) (nativeStructureModule (U : Scheme)),
      ((nativeSameFFiniteCechStructureBaseSlotIso f s).hom.val.app (op W)).hom z = z := by
  intro U z
  rfl

private theorem nativeSameFFiniteCechBaseFace_comp {s t : Finset (Fin (nativeSameFFiniteAffineSize X))}
    (f : X ⟶ Spec R) (a : s ⊆ t) :
    let U := nativeSameFFiniteCechStructureSlotOpen X s
    let V := nativeSameFFiniteCechStructureSlotOpen X t
    let h : V ≤ U := nativeAtlasFiniteIntersection_subset (nativeSameFFiniteAffineOpen X) a
    X.homOfLE h ≫ nativeSameFFiniteCechStructureSlotToBase f s =
      nativeSameFFiniteCechStructureSlotToBase f t := by
  let U := nativeSameFFiniteCechStructureSlotOpen X s
  let V := nativeSameFFiniteCechStructureSlotOpen X t
  let h : V ≤ U := nativeAtlasFiniteIntersection_subset (nativeSameFFiniteAffineOpen X) a
  change X.homOfLE h ≫ (U.ι ≫ f) = V.ι ≫ f
  exact (Category.assoc (X.homOfLE h) U.ι f).symm.trans
    (congrArg (fun z : (V : Scheme) ⟶ X => z ≫ f) (Scheme.homOfLE_ι X h))

def nativeSameFFiniteCechStructureBaseSlotRestriction
    {s t : Finset (Fin (nativeSameFFiniteAffineSize X))} (f : X ⟶ Spec R) (a : s ⊆ t) :
    nativeSameFFiniteCechStructureBaseSlot f s ⟶ nativeSameFFiniteCechStructureBaseSlot f t :=
  let U := nativeSameFFiniteCechStructureSlotOpen X s
  let V := nativeSameFFiniteCechStructureSlotOpen X t
  let h : V ≤ U := nativeAtlasFiniteIntersection_subset (nativeSameFFiniteAffineOpen X) a
  nativeActualStructureDirectImageFactorMap (nativeSameFFiniteCechStructureSlotToBase f s)
    (X.homOfLE h) (nativeSameFFiniteCechStructureSlotToBase f t)
    (nativeSameFFiniteCechBaseFace_comp f a)

theorem nativeSameFFiniteCechStructureBaseSlotRestriction_comm
    {s t : Finset (Fin (nativeSameFFiniteAffineSize X))} (f : X ⟶ Spec R) (a : s ⊆ t) :
    (nativeSameFActualModuleDirectImageFunctor f).map (nativeSameFFiniteCechStructureSlotRestriction X a) ≫
        (nativeSameFFiniteCechStructureBaseSlotIso f t).hom =
      (nativeSameFFiniteCechStructureBaseSlotIso f s).hom ≫
        nativeSameFFiniteCechStructureBaseSlotRestriction f a := by
  let U := nativeSameFFiniteCechStructureSlotOpen X s
  let V := nativeSameFFiniteCechStructureSlotOpen X t
  let h : V ≤ U := nativeAtlasFiniteIntersection_subset (nativeSameFFiniteAffineOpen X) a
  let p := X.homOfLE h
  let g := nativeSameFFiniteCechStructureSlotToBase f s
  let k := nativeSameFFiniteCechStructureSlotToBase f t
  let e : p ≫ U.ι = V.ι := Scheme.homOfLE_ι X h
  let e' : p ≫ g = k := nativeSameFFiniteCechBaseFace_comp f a
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro W
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  let Z := f ⁻¹ᵁ W.unop
  change ((nativeActualStructureDirectImageFactorMap U.ι p V.ι e).val.app (op Z)).hom z =
    ((nativeActualStructureDirectImageFactorMap g p k e').val.app W).hom z
  have h₀ := nativeActualStructureDirectImageFactorMap_read U.ι p V.ι e Z z
  have h₁ := nativeActualStructureDirectImageFactorMap_read g p k e' W.unop z
  exact h₀.trans h₁.symm

#print axioms nativeSameFFiniteCechStructureBaseSlotIso
#print axioms nativeSameFFiniteCechStructureBaseSlotIso_app
#print axioms nativeSameFFiniteCechStructureBaseSlotRestriction_comm
end HigherReconstruction.D5ActualAffine
end
