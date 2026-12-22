import HROriginalKMRegularScalarLocalizations
import HROriginalKMSchemeStalkMultiplication

/-! On the actual Spec, the fixed scalar's germ is its genuine
localization read. Germ cancellation and affine ring cancellation
therefore agree, without any reducedness hypothesis. -/
open AlgebraicGeometry CategoryTheory Opposite
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMSchemeStalkMultiplication
open HROriginalKMRegularScalarLocalizations
universe u

theorem specTopStalkRead (R : CommRingCat.{u}) (x : Spec R) (d : R) :
    topStalkRead (Spec R) x ((Scheme.ΓSpecIso R).inv.hom d) =
      (StructureSheaf.toStalk R x).hom d := by
  have hg : (Scheme.ΓSpecIso R).inv ≫ (Spec R).presheaf.germ ⊤ x trivial =
      StructureSheaf.toStalk R x := by
    calc
      _ = StructureSheaf.toOpen R ⊤ ≫ (Spec R).presheaf.germ ⊤ x trivial := by
        rw [Scheme.ΓSpecIso_inv]
      _ = _ := StructureSheaf.toOpen_germ R ⊤ x trivial
  exact congrArg (fun q => q.hom d) hg

theorem specStalkMulInjective_of_mulInjective (R : CommRingCat.{u}) (d : R)
    (hd : Function.Injective (fun z : R => d * z)) :
    stalkMulInjective (Spec R) ((Scheme.ΓSpecIso R).inv.hom d) := by
  intro x
  rw [specTopStalkRead]
  change Function.Injective (fun z : (Spec.structureSheaf R).presheaf.stalk (x : PrimeSpectrum R) =>
    algebraMap R ((Spec.structureSheaf R).presheaf.stalk (x : PrimeSpectrum R)) d * z)
  exact mul_injective_localization x.asIdeal.primeCompl d hd

theorem specMulInjective_of_stalkMulInjective (R : CommRingCat.{u}) (d : R)
    (hd : stalkMulInjective (Spec R) ((Scheme.ΓSpecIso R).inv.hom d)) :
    Function.Injective (fun z : R => d * z) := by
  let e := (Scheme.ΓSpecIso R).symm.commRingCatIsoToRingEquiv
  intro x y h
  apply e.injective
  apply sectionMulInjective_of_stalkMulInjective (Spec R) ((Scheme.ΓSpecIso R).inv.hom d) hd
  change e d * e x = e d * e y
  simpa only [map_mul] using congrArg e h

theorem global_affine_scalar_pullback {R A : CommRingCat.{u}} {X : Scheme.{u}}
    (p : X ⟶ Spec R) (j : Spec A ⟶ X) (f : R ⟶ A) (h : j ≫ p = Spec.map f) (d : R) :
    j.appTop.hom (p.appTop.hom ((Scheme.ΓSpecIso R).inv.hom d)) =
      (Scheme.ΓSpecIso A).inv.hom (f.hom d) := by
  have hh : (Scheme.ΓSpecIso R).inv ≫ p.appTop ≫ j.appTop = f ≫ (Scheme.ΓSpecIso A).inv := by
    rw [← Scheme.comp_appTop, h, ← Scheme.ΓSpecIso_inv_naturality]
  exact congrArg (fun q => q.hom d) hh

#print axioms specTopStalkRead
#print axioms specStalkMulInjective_of_mulInjective
#print axioms specMulInjective_of_stalkMulInjective
#print axioms global_affine_scalar_pullback
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMSchemeStalkMultiplication
