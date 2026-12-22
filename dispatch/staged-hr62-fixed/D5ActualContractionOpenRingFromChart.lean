import D5ActualOpenSpecSectionIsoOverOpen
import D5ActualAtlasFiniteIntersectionRingLocalization

/-! If the specified open in the genuine contraction is witnessed by
the actual affine localization chart over its target, then its
structure sections are the same localization of the true target ring. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {R A : CommRingCat.{u}}

theorem nativeActualContractionOpen_ringLoc_of_chart_read
    (π : X ⟶ Spec R) (j : Spec A ⟶ X) [IsOpenImmersion j] (W : X.Opens)
    (same : W = j.opensRange) (b : R ⟶ A) (read : j ≫ π = Spec.map b) (S : Submonoid R)
    (loc : letI : Algebra R A := b.hom.toAlgebra
           IsLocalization S A) :
    let D : CommRingCat.{u} := X.presheaf.obj (op W)
    letI : Algebra R D := (show R →+* D from
      nativeActualOpenBaseScalar (nativeActualContractionGammaHom π) W).toAlgebra
    IsLocalization S D := by
  let D : CommRingCat.{u} := X.presheaf.obj (op W)
  letI : Algebra R D := (show R →+* D from
    nativeActualOpenBaseScalar (nativeActualContractionGammaHom π) W).toAlgebra
  letI : Algebra R A := b.hom.toAlgebra
  letI : IsLocalization S A := loc
  let e : D ≃ₐ[R] A :=
    { (nativeActualOpenSpecSectionIso_overOpen j W same).commRingCatIsoToRingEquiv with
      commutes' := nativeActualOpenSpecSectionIso_overOpen_reads_scalar j W same π b read }
  exact IsLocalization.isLocalization_of_algEquiv S e.symm

#print axioms nativeActualContractionOpen_ringLoc_of_chart_read
end HigherReconstruction.D5ActualAffine
end
