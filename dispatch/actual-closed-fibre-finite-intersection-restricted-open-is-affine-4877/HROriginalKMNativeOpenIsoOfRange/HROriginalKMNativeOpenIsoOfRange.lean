import HROriginalKMNativeSpecPushout

/-! Two existing open immersions into the same scheme with
the same underlying open range have inverse maps over it. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMNativeOpenIsoOfRange
universe u
variable {A B X : Scheme.{u}} (f : A ⟶ X) (g : B ⟶ X)
  [IsOpenImmersion f] [IsOpenImmersion g] (h : Set.range f.base = Set.range g.base)

def nativeOpenIsoOfRange : A ≅ B where
  hom := IsOpenImmersion.lift g f h.le
  inv := IsOpenImmersion.lift f g h.ge
  hom_inv_id := by
    apply (cancel_mono f).mp
    simp only [Category.assoc, IsOpenImmersion.lift_fac,Category.id_comp]
  inv_hom_id := by
    apply (cancel_mono g).mp
    simp only [Category.assoc, IsOpenImmersion.lift_fac,Category.id_comp]

theorem nativeOpenIsoOfRange_hom : (nativeOpenIsoOfRange f g h).hom ≫ g = f :=
  IsOpenImmersion.lift_fac _ _ _

theorem nativeOpenIsoOfRange_inv : (nativeOpenIsoOfRange f g h).inv ≫ f = g :=
  IsOpenImmersion.lift_fac _ _ _

#print axioms nativeOpenIsoOfRange_hom
#print axioms nativeOpenIsoOfRange_inv
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMNativeOpenIsoOfRange
