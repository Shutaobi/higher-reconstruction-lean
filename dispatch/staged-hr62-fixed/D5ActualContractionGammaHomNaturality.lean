import D5ActualContractionTopMarkedCorner

/-! The actual structure homomorphism from a contraction target commutes
with the true map of global sections in any given contraction square.
This statement requires neither contraction to have a trivial Stein
factor. Only the old top map must be an isomorphism for the comparison
with its affine target ring. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X Y : Scheme.{u}} {R S : CommRingCat.{u}}

def nativeActualContractionGammaHom (π : X ⟶ Spec R) :
    R →+* X.presheaf.obj (op (⊤ : X.Opens)) :=
  ((Scheme.ΓSpecIso R).inv ≫ π.appTop).hom

theorem nativeActualContractionGammaHom_natural
    (π : X ⟶ Spec R) (π' : Y ⟶ Spec S) (g : Y ⟶ X) (a : R ⟶ S)
    (square : g ≫ π = π' ≫ Spec.map a) (r : R) :
    g.appTop.hom (nativeActualContractionGammaHom π r) = nativeActualContractionGammaHom π' (a.hom r) := by
  have hs : π.appTop ≫ g.appTop = (Spec.map a).appTop ≫ π'.appTop := by
    calc
      _ = (g ≫ π).appTop := (Scheme.comp_appTop g π).symm
      _ = (π' ≫ Spec.map a).appTop := congrArg (fun f : Y ⟶ Spec R => f.appTop) square
      _ = _ := Scheme.comp_appTop π' (Spec.map a)
  have h :
      ((Scheme.ΓSpecIso R).inv ≫ π.appTop) ≫ g.appTop =
        a ≫ ((Scheme.ΓSpecIso S).inv ≫ π'.appTop) := by
    calc
      _ = (Scheme.ΓSpecIso R).inv ≫ ((Spec.map a).appTop ≫ π'.appTop) := by rw [Category.assoc, hs]
      _ = ((Scheme.ΓSpecIso R).inv ≫ (Spec.map a).appTop) ≫ π'.appTop := (Category.assoc _ _ _).symm
      _ = _ := by rw [← Scheme.ΓSpecIso_inv_naturality a, Category.assoc]
  change (((Scheme.ΓSpecIso R).inv ≫ π.appTop) ≫ g.appTop).hom r =
    (a ≫ ((Scheme.ΓSpecIso S).inv ≫ π'.appTop)).hom r
  exact congrArg (fun q : R ⟶ Y.presheaf.obj (op (⊤ : Y.Opens)) => q.hom r) h

def nativeActualContractionGammaEquivOfTop (π : X ⟶ Spec R) (topIso : IsIso π.appTop) :
    R ≃+* X.presheaf.obj (op (⊤ : X.Opens)) := by
  letI : IsIso π.appTop := topIso
  exact ((Scheme.ΓSpecIso R).symm ≪≫ asIso π.appTop).commRingCatIsoToRingEquiv

theorem nativeActualContractionGammaEquivOfTop_reads
    (π : X ⟶ Spec R) (topIso : IsIso π.appTop) (r : R) :
    nativeActualContractionGammaEquivOfTop π topIso r = nativeActualContractionGammaHom π r := rfl

#print axioms nativeActualContractionGammaHom_natural
#print axioms nativeActualContractionGammaEquivOfTop_reads
end HigherReconstruction.D5ActualAffine
end
