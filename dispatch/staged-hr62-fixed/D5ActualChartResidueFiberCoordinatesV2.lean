import D5ActualAtlasFiniteIntersectionRingFace
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! Compute the actual chart fiber of the given T at the given point
x using its true structure-section isomorphism. The field is κ(x)
and the base algebra is induced by the actual chart isomorphism. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct
universe u v
variable {X : Scheme.{u}} {A : CommRingCat.{u}} {T : X.Modules}
variable {I : Type v} [Fintype I] [DecidableEq I]

abbrev nativeActualChartResidueField (x : PrimeSpectrum A) : Type u := x.asIdeal.ResidueField

def nativeActualChartResidueAlgebra
    (j : Spec A ⟶ X) [IsOpenImmersion j] (x : PrimeSpectrum A) :
    Algebra ((X.presheaf.obj (op j.opensRange))) (nativeActualChartResidueField x) :=
  ((algebraMap A (nativeActualChartResidueField x)).comp
    (nativeActualChartRingIso j).hom.hom).toAlgebra

def nativeActualChartResidueCoordinates
    (j : Spec A ⟶ X) [IsOpenImmersion j] (x : PrimeSpectrum A)
    (F : chartSections j.opensRange T ≃ₗ[(X.presheaf.obj (op j.opensRange))] (I → (X.presheaf.obj (op j.opensRange)))) :
    letI : Algebra ((X.presheaf.obj (op j.opensRange))) (nativeActualChartResidueField x) :=
      nativeActualChartResidueAlgebra j x
    (nativeActualChartResidueField x ⊗[(X.presheaf.obj (op j.opensRange))] chartSections j.opensRange T)
      ≃ₗ[nativeActualChartResidueField x] (I → nativeActualChartResidueField x) := by
  let R : CommRingCat.{u} := X.presheaf.obj (op j.opensRange)
  let K := nativeActualChartResidueField x
  letI : Algebra R K := nativeActualChartResidueAlgebra j x
  exact (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl K K) F).trans
    (TensorProduct.piScalarRight R K K I)

theorem nativeActualChartResidueCoordinates_reads
    (j : Spec A ⟶ X) [IsOpenImmersion j] (x : PrimeSpectrum A)
    (F : chartSections j.opensRange T ≃ₗ[(X.presheaf.obj (op j.opensRange))] (I → (X.presheaf.obj (op j.opensRange))))
    (r : chartSections j.opensRange T) (i : I) :
    letI : Algebra ((X.presheaf.obj (op j.opensRange))) (nativeActualChartResidueField x) :=
      nativeActualChartResidueAlgebra j x
    nativeActualChartResidueCoordinates j x F
      ((1 : nativeActualChartResidueField x) ⊗ₜ[(X.presheaf.obj (op j.opensRange))] r) i =
      algebraMap A (nativeActualChartResidueField x) ((nativeActualChartRingIso j).hom (F r i)) := by
  let R : CommRingCat.{u} := X.presheaf.obj (op j.opensRange)
  let K := nativeActualChartResidueField x
  letI : Algebra R K := nativeActualChartResidueAlgebra j x
  change TensorProduct.piScalarRight R K K I
    (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl K K) F ((1 : K) ⊗ₜ[R] r)) i =
      algebraMap R K (F r i)
  rw [TensorProduct.AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply,
    TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul]
  exact (Algebra.smul_def (F r i) (1 : K)).trans (mul_one _)

theorem nativeActualChartResidueField_point_ker (x : PrimeSpectrum A) :
    RingHom.ker (algebraMap A (nativeActualChartResidueField x)) = x.asIdeal :=
  Ideal.ker_algebraMap_residueField x.asIdeal

#print axioms nativeActualChartResidueCoordinates_reads
#print axioms nativeActualChartResidueField_point_ker
end HigherReconstruction.D5ActualAffine
end
