import HigherReconstruction.HR67GZZeroOrdinaryCoordinates
import HigherReconstruction.GZLiteralOriginal

/-! §6.5: the canonical degree-zero projection of the actual complete
Ginzburg model supplies the original marked arrow. The input comparison
is on its true boundary quotient with the quotient and original adic
topologies. No separate representative-level arrow is required. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor Jacobi
open scoped Classical
universe u
variable {k I J R Λ : Type u} [Field k] [Fintype I] {q : GradedQuiver I J}
    [CommRing R] [Algebra k R] [Ring Λ] [Algebra k Λ] [Algebra R Λ] [IsScalarTower k R Λ]
    [IsNoetherianRing R] [IsLocalRing R] [Module.Finite R Λ]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [FiniteDimensional k (R ⧸ IsLocalRing.maximalIdeal R)]
variable (R) (E : CoefficientDifferential (k:=k) q) (v : I → Λ)
local notation "𝓂" => IsLocalRing.maximalIdeal R

def OriginalArrow.ofActualHZero
    (α : (hZeroAlgebra E).T ≃ₐ[k] Λ)
    (cont : @Continuous _ _ (JetQuotient.quotientTopology (boundariesZero E))
      (adicBasis 𝓂 Λ).topology α)
    (marked : ∀ i, α ((boundariesZero E).mkQ (degreeProjection 0 (chart.values (vertex i)))) = v i) :
    OriginalArrow R E v where
  f := α.toLinearMap.comp ((boundariesZero E).mkQ.comp ordinaryZeroCoefficients)
  cont := by
    letI : TopologicalSpace (DegreeZero q → k) := pointTopology (fun (x : DegreeZero q → k) p => x p)
    letI : TopologicalSpace (ZeroArray k q) := JetQuotient.sourceTopology k (PathDegree q 0)
    letI : TopologicalSpace (HZero E) := JetQuotient.quotientTopology (boundariesZero E)
    letI : TopologicalSpace (hZeroAlgebra E).T := JetQuotient.quotientTopology (boundariesZero E)
    letI : TopologicalSpace Λ := (adicBasis 𝓂 Λ).topology
    change Continuous (fun x : DegreeZero q → k => α ((boundariesZero E).mkQ (ordinaryZeroCoefficients x)))
    have hα : Continuous (α : (hZeroAlgebra E).T → Λ) := cont
    have hm : Continuous ((boundariesZero E).mkQ : ZeroArray k q → (hZeroAlgebra E).T) :=
      (JetQuotient.mkQ_quotient (boundariesZero E)).continuous
    have hr : Continuous (ordinaryZeroCoefficients (k:=k) (q:=q)) :=
      ordinaryZeroCoefficients_continuous
    exact hα.comp (hm.comp hr)
  boundary := by
    intro x hx
    have hz : degreeProjection 0 (E.d x) ∈ boundariesZero E := by
      refine ⟨degreeProjection (-1) x, ?_⟩
      change degreeProjection 0 (E.d (extendLinear (-1) (degreeProjection (-1) x))) = _
      rw [extend_project (-1) hx]
    have e : (boundariesZero E).mkQ (degreeProjection 0 (E.d x)) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr hz
    change α ((boundariesZero E).mkQ (ordinaryZeroCoefficients (restrictZero (E.d x)))) = 0
    rw [ordinaryZeroCoefficients_restrict, e, map_zero]
  marked := by
    intro i
    change α ((boundariesZero E).mkQ (ordinaryZeroCoefficients (restrictZero (chart.values (vertex i))))) = v i
    rw [ordinaryZeroCoefficients_restrict]
    exact marked i
  mult := by
    intro x y
    change α ((boundariesZero E).mkQ (ordinaryZeroCoefficients (prodZero x y))) =
      α ((boundariesZero E).mkQ (ordinaryZeroCoefficients x)) *
        α ((boundariesZero E).mkQ (ordinaryZeroCoefficients y))
    rw [ordinaryZeroCoefficients_mul]
    let a : (hZeroAlgebra E).T := (boundariesZero E).mkQ (ordinaryZeroCoefficients x)
    let b : (hZeroAlgebra E).T := (boundariesZero E).mkQ (ordinaryZeroCoefficients y)
    have hm : (boundariesZero E).mkQ (zeroMul (ordinaryZeroCoefficients x) (ordinaryZeroCoefficients y)) =
        (a * b : (hZeroAlgebra E).T) := rfl
    exact (congrArg α hm).trans (map_mul α a b)

omit [Fintype I] [Algebra k R] [IsScalarTower k R Λ] [IsNoetherianRing R] [Module.Finite R Λ]
  [IsAdicComplete 𝓂 R] [FiniteDimensional k (R ⧸ 𝓂)] in
theorem OriginalArrow.ofActualHZero_reads
    (α : (hZeroAlgebra E).T ≃ₐ[k] Λ)
    (cont : @Continuous _ _ (JetQuotient.quotientTopology (boundariesZero E))
      (adicBasis 𝓂 Λ).topology α)
    (marked : ∀ i, α ((boundariesZero E).mkQ (degreeProjection 0 (chart.values (vertex i)))) = v i)
    (x : q.Path → k) :
    (OriginalArrow.ofActualHZero R E v α cont marked).f (restrictZero x) =
      α ((boundariesZero E).mkQ (degreeProjection 0 x)) := by
  change α ((boundariesZero E).mkQ (ordinaryZeroCoefficients (restrictZero x))) = _
  rw [ordinaryZeroCoefficients_restrict]

#print axioms OriginalArrow.ofActualHZero
#print axioms OriginalArrow.ofActualHZero_reads
end HigherReconstruction.PCDual.GZ.Literal
end
