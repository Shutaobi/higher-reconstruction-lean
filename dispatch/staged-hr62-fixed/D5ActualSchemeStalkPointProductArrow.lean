import D5ActualSchemeStalkPointProductSheaf
import D5ActualSchemeModuleStalkModule

/-! Extend a family of actual stalk-linear maps to a morphism of
actual scheme modules with the literal point-product target. The
map at W takes the x-germ, then applies the specified x-map. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}}

abbrev NativeActualSchemeStalkPointArrowFamily (M : X.Modules)
    (I : NativeActualSchemeStalkModuleFamily X) :=
  ∀ x : X, nativeActualSchemeModuleStalk M x ⟶ I x

def nativeActualSchemeStalkPointProductArrow_additive (M : X.Modules)
    (I : NativeActualSchemeStalkModuleFamily X) (h : NativeActualSchemeStalkPointArrowFamily M I) :
    M.val.presheaf ⟶ (nativeActualSchemeStalkPointProductSheaf I).val.presheaf where
  app V := AddCommGrpCat.ofHom
    { toFun := fun z x => h x.val (nativeActualSchemeAdditiveGerm M x.property z)
      map_zero' := by
        funext x
        exact (congrArg (fun t : nativeActualSchemeModuleStalk M x.val => h x.val t)
          (map_zero (nativeActualSchemeAdditiveGerm M x.property))).trans (map_zero (h x.val))
      map_add' := by
        intro z w
        funext x
        let k := nativeActualSchemeAdditiveGerm M x.property
        exact (congrArg (fun t : nativeActualSchemeModuleStalk M x.val => h x.val t)
          (map_add k z w)).trans (map_add (h x.val) (k z) (k w)) }
  naturality V W f := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro z
    funext x
    exact congrArg (fun t : nativeActualSchemeModuleStalk M x.val => h x.val t)
      (TopCat.Presheaf.germ_res_apply' M.val.presheaf f x.val x.property z)

def nativeActualSchemeStalkPointProductArrow (M : X.Modules)
    (I : NativeActualSchemeStalkModuleFamily X) (h : NativeActualSchemeStalkPointArrowFamily M I) :
    M ⟶ nativeActualSchemeStalkPointProductSheaf I := by
  let φ := nativeActualSchemeStalkPointProductArrow_additive M I h
  refine ⟨PresheafOfModules.homMk φ ?_⟩
  intro V r z
  funext x
  let g := nativeActualSchemeAdditiveGerm M x.property
  let a := nativeActualSchemeRingGerm x.property r
  change h x.val (g (r • z)) = a • h x.val (g z)
  have hr : a • g z = g (r • z) := nativeActualSchemeModuleStalk_smul_germ M x.property r z
  exact (congrArg (fun t : nativeActualSchemeModuleStalk M x.val => h x.val t) hr.symm).trans
    ((h x.val).hom.map_smul a (g z))

theorem nativeActualSchemeStalkPointProductArrow_read (M : X.Modules)
    (I : NativeActualSchemeStalkModuleFamily X) (h : NativeActualSchemeStalkPointArrowFamily M I)
    (V : X.Opens) (z : chartSections V M) (x : {x : X // x ∈ V}) :
    ((nativeActualSchemeStalkPointProductArrow M I h).val.app (op V) z :
      NativeActualSchemePointProductSections (nativeActualSchemeStalkPointGroups I) V) x =
      h x.val (nativeActualSchemeAdditiveGerm M x.property z) := rfl

#print axioms nativeActualSchemeStalkPointProductArrow_additive
#print axioms nativeActualSchemeStalkPointProductArrow
#print axioms nativeActualSchemeStalkPointProductArrow_read
end HigherReconstruction.D5ActualAffine
end
