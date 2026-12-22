import D5ActualCechOpenRepresentableSlot

/-! The actual free-representable module presheaf on the given scheme.
The two functor laws use the original ring restrictions, and identity
and composition of the actual opens. No cohomology is asserted. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite

universe u
variable {X : Scheme.{u}}

def nativeActualOpenFreeRepresentable (U : X.Opens) :
    PresheafOfModules.{u} X.ringCatSheaf.val where
  obj V := nativeActualOpenFreeRepresentableSlot U V
  map f := nativeActualOpenFreeRepresentableRestrict U f
  map_id V := by
    apply ModuleCat.hom_ext
    apply LinearMap.toAddMonoidHom_injective
    apply Finsupp.addHom_ext
    intro q a
    change nativeActualOpenFreeRepresentableRestrict U (𝟙 V) (Finsupp.single q a) =
      Finsupp.single q a
    have hq : (𝟙 V).unop ≫ q = q := Subsingleton.elim _ _
    have ha : (X.ringCatSheaf.val.map (𝟙 V)).hom a = a :=
      congrArg (fun h : X.ringCatSheaf.val.obj V ⟶ X.ringCatSheaf.val.obj V => h.hom a)
        (X.ringCatSheaf.val.map_id V)
    rw [nativeActualOpenFreeRepresentableRestrict_single, hq, ha]
  map_comp {V W Z} f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.toAddMonoidHom_injective
    apply Finsupp.addHom_ext
    intro q a
    change nativeActualOpenFreeRepresentableRestrict U (f ≫ g) (Finsupp.single q a) =
      nativeActualOpenFreeRepresentableRestrict U g
        (nativeActualOpenFreeRepresentableRestrict U f (Finsupp.single q a))
    have hq : (f ≫ g).unop ≫ q = g.unop ≫ (f.unop ≫ q) := Subsingleton.elim _ _
    have ha : (X.ringCatSheaf.val.map (f ≫ g)).hom a =
        (X.ringCatSheaf.val.map g).hom ((X.ringCatSheaf.val.map f).hom a) :=
      congrArg (fun h : X.ringCatSheaf.val.obj V ⟶ X.ringCatSheaf.val.obj Z => h.hom a)
        (X.ringCatSheaf.val.map_comp f g)
    rw [nativeActualOpenFreeRepresentableRestrict_single U (f ≫ g) q a,
      nativeActualOpenFreeRepresentableRestrict_single U f q a,
      nativeActualOpenFreeRepresentableRestrict_single U g (f.unop ≫ q)
        ((X.ringCatSheaf.val.map f).hom a), hq, ha]

#print axioms nativeActualOpenFreeRepresentable
end HigherReconstruction.D5ActualAffine
end
