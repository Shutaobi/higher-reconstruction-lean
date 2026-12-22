import HigherReconstruction.HR67GZCanonicalArrowNativeMaps

/-! The actual native map on an actual zeroth quotient class. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor Jacobi
open Ordinary Unbounded Joint
open scoped Classical
universe u
variable {k I J R Λ : Type u} [Field k] [Fintype I] {q : GradedQuiver I J}
    [CommRing R] [Algebra k R] [Ring Λ] [Algebra k Λ] [Algebra R Λ] [IsScalarTower k R Λ]
    [IsNoetherianRing R] [IsLocalRing R] [Module.Finite R Λ]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [FiniteDimensional k (R ⧸ IsLocalRing.maximalIdeal R)]
variable (R) (X : HAdjoin.Data k Λ) {e : I}
    (E : CoefficientDifferential (k:=k) q)
local notation "𝓂" => IsLocalRing.maximalIdeal R

theorem canonicalHZeroCoefficientArrow_zeroMap_mk
    (v : I → Λ) (α : (hZeroAlgebra E).T ≃ₐ[k] Λ)
    (cont : @Continuous _ _ (JetQuotient.quotientTopology (boundariesZero E)) (adicBasis 𝓂 Λ).topology α)
    (marked : ∀ i, α ((boundariesZero E).mkQ (degreeProjection 0 (chart.values (vertex i)))) = v i)
    (free : v e = X.e) (total : (∑ i, v i) = 1)
    (z : (whole (nativeGZSourcePC E)).Z 0) :
    canonicalHZeroCoefficientArrow_zeroMap R X E v α cont marked free total
        (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk
        ((canonicalHZeroCoefficientArrow_wholeMap R X E v α cont marked free total).cycles 0 z) :=
  (canonicalHZeroCoefficientArrow_wholeMap R X E v α cont marked free total).onH_mk 0 z

#print axioms canonicalHZeroCoefficientArrow_zeroMap_mk
end HigherReconstruction.PCDual.GZ.Literal
end
