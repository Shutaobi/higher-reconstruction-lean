import D5ActualChartResidueFiberCoordinates
import D5ActualTautologicalColumns

/-! Tensor the literal marked projection to κ(x), with the canonical
trivialization of the original O summand. The distinguished path is
sent to one, not just to an unspecified nonzero multiple. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct
universe u
variable {X : Scheme.{u}} {A : CommRingCat.{u}} {T : X.Modules}

def nativeActualChartResidueProjection
    (j : Spec A ⟶ X) [IsOpenImmersion j] (x : PrimeSpectrum A)
    (p₀ : T ⟶ nativeStructureModule X) :
    let R := X.presheaf.obj (op j.opensRange)
    let K := nativeActualChartResidueField x
    letI : Algebra R K := nativeActualChartResidueAlgebra j x
    (K ⊗[R] chartSections j.opensRange T) →ₗ[K] K := by
  let R : CommRingCat.{u} := X.presheaf.obj (op j.opensRange)
  let K := nativeActualChartResidueField x
  letI : Algebra R K := nativeActualChartResidueAlgebra j x
  let p : chartSections j.opensRange T →ₗ[R] R := (p₀.val.app (op j.opensRange)).hom
  exact (TensorProduct.AlgebraTensorModule.rid R K K).toLinearMap.comp
    (TensorProduct.AlgebraTensorModule.map (LinearMap.id : K →ₗ[K] K) p)

theorem nativeActualChartResidueProjection_reads
    (j : Spec A ⟶ X) [IsOpenImmersion j] (x : PrimeSpectrum A)
    (p₀ : T ⟶ nativeStructureModule X) (r : chartSections j.opensRange T) :
    let R := X.presheaf.obj (op j.opensRange)
    let K := nativeActualChartResidueField x
    letI : Algebra R K := nativeActualChartResidueAlgebra j x
    nativeActualChartResidueProjection j x p₀ ((1 : K) ⊗ₜ[R] r) =
      algebraMap R K (p₀.val.app (op j.opensRange) r) := by
  let R : CommRingCat.{u} := X.presheaf.obj (op j.opensRange)
  let K := nativeActualChartResidueField x
  letI : Algebra R K := nativeActualChartResidueAlgebra j x
  let p : chartSections j.opensRange T →ₗ[R] R := (p₀.val.app (op j.opensRange)).hom
  change TensorProduct.AlgebraTensorModule.rid R K K
    (TensorProduct.AlgebraTensorModule.map (LinearMap.id : K →ₗ[K] K) p ((1 : K) ⊗ₜ[R] r)) =
      algebraMap R K (p r)
  rw [TensorProduct.AlgebraTensorModule.map_tmul, LinearMap.id_apply, TensorProduct.AlgebraTensorModule.rid_tmul]
  exact (Algebra.smul_def (p r) (1 : K)).trans (mul_one _)

theorem nativeActualChartResidueProjection_reads_original_e0
    (j : Spec A ⟶ X) [IsOpenImmersion j] (x : PrimeSpectrum A)
    (j₀ : nativeStructureModule X ⟶ T) (p₀ : T ⟶ nativeStructureModule X) (e₀ : T ⟶ T)
    (split : j₀ ≫ p₀ = 𝟙 (nativeStructureModule X)) (mark : p₀ ≫ j₀ = e₀) :
    let R := X.presheaf.obj (op j.opensRange)
    let K := nativeActualChartResidueField x
    letI : Algebra R K := nativeActualChartResidueAlgebra j x
    nativeActualChartResidueProjection j x p₀
      ((1 : K) ⊗ₜ[R] nativeActualTautologicalColumn j₀ e₀ j.opensRange) = 1 := by
  let R : CommRingCat.{u} := X.presheaf.obj (op j.opensRange)
  let K := nativeActualChartResidueField x
  letI : Algebra R K := nativeActualChartResidueAlgebra j x
  let s := actualMarkedUnitSplitAt_ofSameSheaf j₀ p₀ e₀ split mark j.opensRange
  have hs : s.projection (s.inclusion (1 : R)) = 1 :=
    LinearMap.congr_fun s.retract (1 : R)
  change nativeActualChartResidueProjection j x p₀
    ((1 : K) ⊗ₜ[R] nativeActualTautologicalColumn j₀ e₀ j.opensRange) = 1
  rw [nativeActualChartResidueProjection_reads,
    nativeActualTautologicalColumn_marked_unit j₀ p₀ e₀ split mark]
  change algebraMap R K (s.projection (s.inclusion (1 : R))) = 1
  rw [hs, map_one]

#print axioms nativeActualChartResidueProjection_reads
#print axioms nativeActualChartResidueProjection_reads_original_e0
end HigherReconstruction.D5ActualAffine
end
