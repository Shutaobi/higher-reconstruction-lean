import D5ActualOriginalOldSixthFieldTensorRead

/-! Surjectivity onto the actual old sixth field fibre over Wire.
The source is the true Cartan-specialized old PuH open. The proof
uses its own two exact coefficient and old-chart tensor legs. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixthPuHPolynomial
open HROriginalSecondChartOriginalSurface HROriginalOldWireFieldFibre
open scoped TensorProduct
universe u
variable {K F : Type u} [Field K] [CharZero K] [Field F]
variable (rho : HROriginalWireBase.Surface K →+* F)

theorem originalOldSixthFieldOpenToWireFibre_surjective :
    Function.Surjective (originalOldSixthFieldOpenToWireFibre rho) := by
  let S := HROriginalWireBase.Surface K
  let q := originalSixthSurfaceScalar K
  letI : Algebra S F := rho.toAlgebra
  letI : Algebra S (OldUPrincipal K) := q.toAlgebra
  let f := originalOldSixthFieldOpenToWireFibre rho
  let e := oldSixthPuHPolynomialEquiv K
  change Function.Surjective (f : OriginalOldSixthFieldOpen rho → F ⊗[S] OldUPrincipal K)
  intro z
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero f⟩
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, (map_add f a b).trans (congrArg₂ (· + ·) ha hb)⟩
  | tmul s a =>
    let x := originalOldSixthFieldOpen_scalar rho s
    let y := originalOldSixthFieldOpen_read rho (e a)
    refine ⟨x * y, ?_⟩
    have hx : f x = originalOldWireAffineField_scalar q rho s :=
      originalOldSixthFieldOpenToWireFibre_reads_base rho s
    have hy : f y = originalOldWireAffineField_source q rho a :=
      (originalOldSixthFieldOpenToWireFibre_reads_old rho (e a)).trans
        (congrArg (originalOldWireAffineField_source q rho) (e.symm_apply_apply a))
    change f (x * y) = s ⊗ₜ[S] a
    rw [map_mul, hx, hy]
    change (s ⊗ₜ[S] (1 : OldUPrincipal K)) * ((1 : F) ⊗ₜ[S] a) = s ⊗ₜ[S] a
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

#print axioms originalOldSixthFieldOpenToWireFibre_surjective
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixthPuHPolynomial
end
