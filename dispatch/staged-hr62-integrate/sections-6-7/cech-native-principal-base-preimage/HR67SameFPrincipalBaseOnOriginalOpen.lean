import HigherReconstruction.HR67SameFOriginalOpenChartToBase
import HigherReconstruction.HR67SameFGenericBasicOpenDetection

/-! The pullback of a principal open in the original affine base is
the principal open for the original chart scalar on the same open
scheme of X. No affineness of that chart or flatness of f is assumed;
when the chart is affine this is its actual section-localization cut. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
universe u
variable {X : Scheme.{u}} {R : CommRingCat.{u}}

theorem nativeSameFOpenChartScalar_toInclAppTop (f : X ⟶ Spec R) (U : X.Opens) :
    nativeSameFOpenChartScalarCat f U ≫ U.topIso.inv =
      (Scheme.ΓSpecIso R).inv ≫ (U.ι ≫ f).appTop := by
  change (((Scheme.ΓSpecIso R).inv ≫ f.appTop) ≫
      X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op) ≫ U.topIso.inv =
    (Scheme.ΓSpecIso R).inv ≫ (U.ι ≫ f).appTop
  rw [Category.assoc, nativeSameFOpenChartRestrictionToTop U, Scheme.comp_appTop, Category.assoc]

theorem nativeSameFOpenChartBasePrincipal_preimage (f : X ⟶ Spec R) (U : X.Opens) (a : R) :
    (U.ι ≫ f) ⁻¹ᵁ (PrimeSpectrum.basicOpen a) =
      (U : Scheme).basicOpen (U.topIso.inv.hom ((nativeSameFOpenChartScalarCat f U).hom a)) := by
  let e := (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv
  let aB : Γ((Spec R), (⊤ : (Spec R).Opens)) := (Scheme.ΓSpecIso R).inv.hom a
  have haB : e aB = a := e.apply_symm_apply a
  have hbase : (Spec R).basicOpen aB = PrimeSpectrum.basicOpen a :=
    (AlgebraicGeometry.basicOpen_eq_of_affine' aB).trans
      (congrArg (fun r : R => PrimeSpectrum.basicOpen r) haB)
  have hscalar : U.topIso.inv.hom ((nativeSameFOpenChartScalarCat f U).hom a) =
      (U.ι ≫ f).appTop.hom aB :=
    congrArg (fun g : R ⟶ Γ((U : Scheme), (⊤ : (U : Scheme).Opens)) => g.hom a)
      (nativeSameFOpenChartScalar_toInclAppTop f U)
  rw [← hbase, Scheme.preimage_basicOpen_top, hscalar]

#print axioms nativeSameFOpenChartScalar_toInclAppTop
#print axioms nativeSameFOpenChartBasePrincipal_preimage
end HigherReconstruction.D5ActualAffine
end
