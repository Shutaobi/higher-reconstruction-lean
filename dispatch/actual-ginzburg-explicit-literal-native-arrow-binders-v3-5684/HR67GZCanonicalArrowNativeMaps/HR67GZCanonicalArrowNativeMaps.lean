import HigherReconstruction.HR67GZNativeHZeroEquiv
import HigherReconstruction.HR67OriginalLambdaHZeroEquiv
import HigherReconstruction.HR67GZArrowFromActualHZero

/-! Fixed typed carriers for the same native canonical arrow. Both
graded complexes are literally the original chart complexes. -/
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

def canonicalHZeroCoefficientArrow
    (v : I → Λ) (α : (hZeroAlgebra E).T ≃ₐ[k] Λ)
    (cont : @Continuous _ _ (JetQuotient.quotientTopology (boundariesZero E)) (adicBasis 𝓂 Λ).topology α)
    (marked : ∀ i, α ((boundariesZero E).mkQ (degreeProjection 0 (chart.values (vertex i)))) = v i)
    (free : v e = X.e) (total : (∑ i, v i) = 1) :
    CoefficientArrow E e (Canonical.start R X) :=
  ((OriginalArrow.ofActualHZero R E v α cont marked).zero X e free total).extend
    (start_single R X)

def canonicalHZeroCoefficientArrow_chain
    (v : I → Λ) (α : (hZeroAlgebra E).T ≃ₐ[k] Λ)
    (cont : @Continuous _ _ (JetQuotient.quotientTopology (boundariesZero E)) (adicBasis 𝓂 Λ).topology α)
    (marked : ∀ i, α ((boundariesZero E).mkQ (degreeProjection 0 (chart.values (vertex i)))) = v i)
    (free : v e = X.e) (total : (∑ i, v i) = 1) :
    CompletedFiltration.Chain (nativeGZSourcePC E) (originalLambdaPC R X) :=
  (canonicalHZeroCoefficientArrow R X E v α cont marked free total).chain

def canonicalHZeroCoefficientArrow_wholeMap
    (v : I → Λ) (α : (hZeroAlgebra E).T ≃ₐ[k] Λ)
    (cont : @Continuous _ _ (JetQuotient.quotientTopology (boundariesZero E)) (adicBasis 𝓂 Λ).topology α)
    (marked : ∀ i, α ((boundariesZero E).mkQ (degreeProjection 0 (chart.values (vertex i)))) = v i)
    (free : v e = X.e) (total : (∑ i, v i) = 1) :
    CompletedFiltration.Compatible (canonicalHZeroCoefficientArrow_chain R X E v α cont marked free total)
      (whole (nativeGZSourcePC E)) (whole (originalLambdaPC R X)) :=
  CompletedFiltration.wholeMap (A := nativeGZSourcePC E) (B := originalLambdaPC R X)
    (canonicalHZeroCoefficientArrow_chain R X E v α cont marked free total)

def canonicalHZeroCoefficientArrow_zeroMap
    (v : I → Λ) (α : (hZeroAlgebra E).T ≃ₐ[k] Λ)
    (cont : @Continuous _ _ (JetQuotient.quotientTopology (boundariesZero E)) (adicBasis 𝓂 Λ).topology α)
    (marked : ∀ i, α ((boundariesZero E).mkQ (degreeProjection 0 (chart.values (vertex i)))) = v i)
    (free : v e = X.e) (total : (∑ i, v i) = 1) :
    (whole (nativeGZSourcePC E)).H 0 →ₗ[k] (whole (originalLambdaPC R X)).H 0 :=
  (canonicalHZeroCoefficientArrow_wholeMap R X E v α cont marked free total).onH (0 : ℤ)

theorem canonicalHZeroCoefficientArrow_zeroMap_mk
    (v : I → Λ) (α : (hZeroAlgebra E).T ≃ₐ[k] Λ)
    (cont : @Continuous _ _ (JetQuotient.quotientTopology (boundariesZero E)) (adicBasis 𝓂 Λ).topology α)
    (marked : ∀ i, α ((boundariesZero E).mkQ (degreeProjection 0 (chart.values (vertex i)))) = v i)
    (free : v e = X.e) (total : (∑ i, v i) = 1)
    (z : (whole (nativeGZSourcePC E)).Z 0) :
    canonicalHZeroCoefficientArrow_zeroMap R X E v α cont marked free total
        (((whole (nativeGZSourcePC E)).Bd 0).mkQ z) =
      Submodule.Quotient.mk
        ((canonicalHZeroCoefficientArrow_wholeMap R X E v α cont marked free total).cycles 0 z) :=
  (canonicalHZeroCoefficientArrow_wholeMap R X E v α cont marked free total).onH_mk 0 z

theorem canonicalHZeroCoefficientArrow_chain_read
    (v : I → Λ) (α : (hZeroAlgebra E).T ≃ₐ[k] Λ)
    (cont : @Continuous _ _ (JetQuotient.quotientTopology (boundariesZero E)) (adicBasis 𝓂 Λ).topology α)
    (marked : ∀ i, α ((boundariesZero E).mkQ (degreeProjection 0 (chart.values (vertex i)))) = v i)
    (free : v e = X.e) (total : (∑ i, v i) = 1)
    (z : Dual k (Test k I J q)) :
    (canonicalHZeroCoefficientArrow_chain R X E v α cont marked free total).f z =
      (Canonical.presentation R X).E
        ((OriginalArrow.ofActualHZero R E v α cont marked).f (restrictZero (chart.values z))) := rfl

#print axioms canonicalHZeroCoefficientArrow
#print axioms canonicalHZeroCoefficientArrow_zeroMap_mk
#print axioms canonicalHZeroCoefficientArrow_chain_read
end HigherReconstruction.PCDual.GZ.Literal
end
