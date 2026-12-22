import Mathlib.AlgebraicGeometry.Gluing

/-! On a genuine native open cover, equality of pullbacks of global
sections detects equality of the global sections. -/
open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMGlobalSectionsCover

universe v u
theorem globalSectionsMap_ext_of_openCover {X : Scheme.{u}} {R : CommRingCat.{u}}
    (U : Scheme.OpenCover.{v} X) {f g : R ⟶ Γ(X, ⊤)}
    (h : ∀ i, f ≫ (U.f i).appTop = g ≫ (U.f i).appTop) : f = g := by
  apply CommRingCat.hom_ext_iff.mpr
  apply RingHom.ext
  intro r
  change f r = g r
  refine TopCat.Presheaf.section_ext X.sheaf ⊤ _ _ ?_
  intro x _
  obtain ⟨i, y, hy⟩ := U.exists_eq x
  subst x
  let e := U.f i
  letI : IsOpenImmersion e := U.map_prop i
  letI : IsIso (e.stalkMap y) := LocallyRingedSpace.IsOpenImmersion.stalk_iso e.toLRSHom y
  have he : Function.Injective (e.stalkMap y) :=
    (ConcreteCategory.bijective_of_isIso (C := CommRingCat) (e.stalkMap y)).1
  have hxy : e.appTop (f r) = e.appTop (g r) :=
    DFunLike.congr_fun (CommRingCat.hom_ext_iff.mp (h i)) r
  apply he
  change e.stalkMap y (X.presheaf.germ ⊤ (e.base y) trivial (f r)) =
    e.stalkMap y (X.presheaf.germ ⊤ (e.base y) trivial (g r))
  calc
    _ = (U.X i).presheaf.germ ⊤ y trivial (e.appTop (f r)) :=
      Scheme.stalkMap_germ_apply e ⊤ y trivial (f r)
    _ = (U.X i).presheaf.germ ⊤ y trivial (e.appTop (g r)) :=
      congrArg (fun z : Γ(U.X i, ⊤) => (U.X i).presheaf.germ ⊤ y trivial z) hxy
    _ = _ := (Scheme.stalkMap_germ_apply e ⊤ y trivial (g r)).symm

#print axioms globalSectionsMap_ext_of_openCover

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMGlobalSectionsCover
