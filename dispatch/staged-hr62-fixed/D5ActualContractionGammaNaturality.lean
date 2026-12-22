import D5ActualContractionTopMarkedCorner

/-! Use the actual commuting contraction square to determine the map
on Γ(O). This comparison does not prove that either morphism has normal
target or trivial Stein factorization; the units that witness these are
still attached to the corresponding specified contraction morphisms. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X Y : Scheme.{u}} {R S : CommRingCat.{u}}

theorem nativeActualContractionGammaRingEquiv_natural
    (π : X ⟶ Spec R) (π' : Y ⟶ Spec S) (g : Y ⟶ X) (a : R ⟶ S)
    (square : g ≫ π = π' ≫ Spec.map a)
    (unit : IsIso π.c) (unit' : IsIso π'.c) (r : R) :
    g.appTop.hom (nativeActualContractionGammaRingEquiv π unit r) =
      nativeActualContractionGammaRingEquiv π' unit' (a.hom r) := by
  have hs : π.appTop ≫ g.appTop = (Spec.map a).appTop ≫ π'.appTop := by
    calc
      _ = (g ≫ π).appTop := (Scheme.comp_appTop g π).symm
      _ = (π' ≫ Spec.map a).appTop := congrArg (fun f : Y ⟶ Spec R => f.appTop) square
      _ = _ := Scheme.comp_appTop π' (Spec.map a)
  have h :
      ((Scheme.ΓSpecIso R).inv ≫ π.appTop) ≫ g.appTop =
        a ≫ ((Scheme.ΓSpecIso S).inv ≫ π'.appTop) := by
    calc
      _ = (Scheme.ΓSpecIso R).inv ≫ ((Spec.map a).appTop ≫ π'.appTop) := by
        rw [Category.assoc, hs]
      _ = ((Scheme.ΓSpecIso R).inv ≫ (Spec.map a).appTop) ≫ π'.appTop :=
        (Category.assoc _ _ _).symm
      _ = _ := by rw [← Scheme.ΓSpecIso_inv_naturality a, Category.assoc]
  change (((Scheme.ΓSpecIso R).inv ≫ π.appTop) ≫ g.appTop).hom r =
    (a ≫ ((Scheme.ΓSpecIso S).inv ≫ π'.appTop)).hom r
  exact congrArg (fun q : R ⟶ Y.presheaf.obj (op (⊤ : Y.Opens)) => q.hom r) h

#print axioms nativeActualContractionGammaRingEquiv_natural
end HigherReconstruction.D5ActualAffine
end
