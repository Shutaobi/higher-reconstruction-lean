import D5ActualAtlasFiniteIntersectionRingFace
import HigherReconstruction.HR67SameFOriginalOpenChartToBase

/-! Identify the actual f-scalar in the original affine chart ring.
The chart's section isomorphism is 1798's, including its range and
appLE. The denominator used by 1807 is the old original scalar, not
an element identified after choosing a different affine chart. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {R A : CommRingCat.{u}}

theorem nativeSameFOriginalAffineChartTopRingIso_appTop (j : Spec A ⟶ X) [IsOpenImmersion j] :
    X.presheaf.map (homOfLE (le_top : j.opensRange ≤ ⊤)).op ≫
        (nativeActualOpenTopRingIso j j.opensRange rfl).hom = j.appTop := by
  rw [nativeActualOpenTopRingIso_hom, Scheme.Hom.map_appLE]
  exact Scheme.Hom.appLE_eq_app j (U := (⊤ : X.Opens))

theorem nativeSameFOriginalChartScalarInCoordinates (f : X ⟶ Spec R) (j : Spec A ⟶ X)
    [IsOpenImmersion j] :
    nativeSameFOpenChartScalarCat f j.opensRange ≫ (nativeActualChartRingIso j).hom =
      ((Scheme.ΓSpecIso R).inv ≫ (j ≫ f).appTop) ≫ (Scheme.ΓSpecIso A).hom := by
  let q := (Scheme.ΓSpecIso R).inv ≫ f.appTop
  let p := X.presheaf.map (homOfLE (le_top : j.opensRange ≤ ⊤)).op
  let c := (nativeActualOpenTopRingIso j j.opensRange rfl).hom
  let e := (Scheme.ΓSpecIso A).hom
  have hp : p ≫ c = j.appTop := nativeSameFOriginalAffineChartTopRingIso_appTop j
  change (q ≫ p) ≫ (c ≫ e) = ((Scheme.ΓSpecIso R).inv ≫ (j ≫ f).appTop) ≫ e
  calc
    _ = q ≫ ((p ≫ c) ≫ e) := by simp only [Category.assoc]
    _ = q ≫ (j.appTop ≫ e) := by rw [hp]
    _ = _ := by simp only [q, Scheme.comp_appTop, Category.assoc]

abbrev nativeSameFOriginalPrincipalChartCoordinate (f : X ⟶ Spec R) (j : Spec A ⟶ X)
    (a : R) : A :=
  (Scheme.ΓSpecIso A).hom.hom ((j ≫ f).appTop.hom ((Scheme.ΓSpecIso R).inv.hom a))

theorem nativeSameFOriginalPrincipalChartDenominator (f : X ⟶ Spec R) (j : Spec A ⟶ X)
    [IsOpenImmersion j] (a : R) :
    (nativeActualChartRingIso j).inv (nativeSameFOriginalPrincipalChartCoordinate f j a) =
      (nativeSameFOpenChartScalarCat f j.opensRange).hom a := by
  let c := nativeActualChartRingIso j
  let z := (nativeSameFOpenChartScalarCat f j.opensRange).hom a
  let b := nativeSameFOriginalPrincipalChartCoordinate f j a
  have hb : c.hom.hom z = b :=
    congrArg (fun k : R ⟶ A => k.hom a) (nativeSameFOriginalChartScalarInCoordinates f j)
  change c.inv.hom b = z
  calc
    _ = c.inv.hom (c.hom.hom z) := congrArg (fun u : A => c.inv.hom u) hb.symm
    _ = z := c.commRingCatIsoToRingEquiv.symm_apply_apply z

#print axioms nativeSameFOriginalAffineChartTopRingIso_appTop
#print axioms nativeSameFOriginalChartScalarInCoordinates
#print axioms nativeSameFOriginalPrincipalChartDenominator
end HigherReconstruction.D5ActualAffine
end
