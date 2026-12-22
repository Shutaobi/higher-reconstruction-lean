import D5ActualOpenSpecSectionIso
import D5ActualLocalizationFlatBasic

/-! Transfer actual flatness of a fixed affine coordinate ring to
the true structure sheaf sections, with the fixed scalar readback.
This does not infer flatness of the chart or replace the sheaf ring. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {B R : CommRingCat.{u}}

theorem nativeActualOpenSpecSections_flat_ofExactScalar
    (π : X ⟶ Spec B) (j : Spec R ⟶ X) [IsOpenImmersion j] (b : B ⟶ R)
    (read : j ≫ π = Spec.map b)
    (flat : letI : Algebra B R := b.hom.toAlgebra; Module.Flat B R) :
    letI : Algebra B (X.presheaf.obj (op j.opensRange)) :=
      (nativeActualOpenBaseScalar (nativeActualContractionGammaHom π) j.opensRange).toAlgebra
    Module.Flat B (X.presheaf.obj (op j.opensRange)) := by
  let S : CommRingCat.{u} := X.presheaf.obj (op j.opensRange)
  letI : Algebra B S :=
    (nativeActualOpenBaseScalar (nativeActualContractionGammaHom π) j.opensRange).toAlgebra
  letI : Algebra B R := b.hom.toAlgebra
  letI : Module.Flat B R := flat
  let e : S ≃ₐ[B] R :=
    { (nativeActualOpenSpecSectionIso j).commRingCatIsoToRingEquiv with
      commutes' := nativeActualOpenSpecSectionIso_reads_scalar j π b read }
  exact Module.Flat.of_linearEquiv e.symm.toLinearEquiv

#print axioms nativeActualOpenSpecSections_flat_ofExactScalar
end HigherReconstruction.D5ActualAffine
end
