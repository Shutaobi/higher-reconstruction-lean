import D5ActualAtlasFiniteIntersectionRingFace
import D5ActualOpenSpecSectionIso

/-! Both previously checked affine section identifications use
the same structure-sheaf app of the given chart. In particular
the denominator from the contraction target is the original one. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {A R : CommRingCat.{u}}

theorem nativeActualChartRingIso_sameSpecHom
    (j : Spec A ⟶ X) [IsOpenImmersion j] :
    (nativeActualChartRingIso j).hom = (nativeActualOpenSpecSectionIso j).hom := by
  change (nativeActualOpenTopRingIso j j.opensRange rfl).hom ≫ (Scheme.ΓSpecIso A).hom =
    (nativeActualOpenSpecSectionIso j).hom
  exact congrArg
    (fun f : X.presheaf.obj (op j.opensRange) ⟶ (Spec A).presheaf.obj (op ⊤) =>
      f ≫ (Scheme.ΓSpecIso A).hom)
    (nativeActualOpenTopRingIso_hom j j.opensRange rfl)

theorem nativeActualContractionChart_inverse_reads_scalar
    (j : Spec A ⟶ X) [IsOpenImmersion j] (π : X ⟶ Spec R)
    (b : R ⟶ A) (read : j ≫ π = Spec.map b) (a : R) :
    (nativeActualChartRingIso j).inv (b.hom a) =
      nativeActualOpenBaseScalar (nativeActualContractionGammaHom π) j.opensRange a := by
  let E := nativeActualChartRingIso j
  have h : E.hom (nativeActualOpenBaseScalar (nativeActualContractionGammaHom π) j.opensRange a) =
      b.hom a := by
    rw [nativeActualChartRingIso_sameSpecHom j]
    exact nativeActualOpenSpecSectionIso_reads_scalar j π b read a
  apply E.commRingCatIsoToRingEquiv.injective
  change E.hom (E.inv (b.hom a)) =
    E.hom (nativeActualOpenBaseScalar (nativeActualContractionGammaHom π) j.opensRange a)
  exact (congrArg (fun f : A ⟶ A => f (b.hom a)) E.inv_hom_id).trans h.symm

#print axioms nativeActualChartRingIso_sameSpecHom
#print axioms nativeActualContractionChart_inverse_reads_scalar
end HigherReconstruction.D5ActualAffine
end
