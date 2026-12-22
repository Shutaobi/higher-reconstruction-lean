import HigherReconstruction.HR67GZZeroOrdinaryCoordinates
import HigherReconstruction.GZLiteralOriginal

/-! The actual original coefficient arrow already supplies continuity and
the original vertex values of its induced degree-zero algebra map. These
two reads are not separate assumptions on the induced map. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor
open scoped Classical
universe u
variable {k I J : Type u} [Field k] {q : GradedQuiver I J}

/-- The inverse coordinate substitution on the same full degree-zero arrays. -/
def originalZeroArrayAsDegreeZero (y : ZeroArray k q) : DegreeZero q → k :=
  fun p => y (ordinaryZeroIndices q p)

theorem ordinaryZeroCoefficients_originalZeroArrayAsDegreeZero (y : ZeroArray k q) :
    ordinaryZeroCoefficients (originalZeroArrayAsDegreeZero y) = y := by
  funext p
  change y (ordinaryZeroIndices q ((ordinaryZeroIndices q).symm p)) = y p
  exact congrArg y ((ordinaryZeroIndices q).apply_symm_apply p)

theorem originalZeroArrayAsDegreeZero_continuous :
    @Continuous _ _ (JetQuotient.sourceTopology k (PathDegree q 0))
      (pointTopology (fun (f : DegreeZero q → k) p => f p))
      (originalZeroArrayAsDegreeZero (k:=k) (q:=q)) := by
  unfold JetQuotient.sourceTopology
  exact continuous_point (fun (f : DegreeZero q → k) p => f p)
    (fun p => point_continuous (fun (f : ZeroArray k q) j => f j) (ordinaryZeroIndices q p))

variable {R Λ : Type u} [CommRing R] [Ring Λ] [Algebra k Λ] [Algebra R Λ]
  [IsLocalRing R]
variable {E : CoefficientDifferential (k:=k) q} {v : I → Λ}
local notation "𝓂" => IsLocalRing.maximalIdeal R

theorem OriginalArrow.actualHZero_continuous_of_read
    (F : OriginalArrow R E v) (α : (hZeroAlgebra E).T ≃ₐ[k] Λ)
    (read : ∀ x : DegreeZero q → k,
      α ((boundariesZero E).mkQ (ordinaryZeroCoefficients x)) = F.f x) :
    @Continuous _ _ (JetQuotient.quotientTopology (boundariesZero E))
      (adicBasis 𝓂 Λ).topology α := by
  letI : TopologicalSpace (DegreeZero q → k) := pointTopology (fun (x : DegreeZero q → k) p => x p)
  letI : TopologicalSpace (ZeroArray k q) := JetQuotient.sourceTopology k (PathDegree q 0)
  letI : TopologicalSpace (HZero E) := JetQuotient.quotientTopology (boundariesZero E)
  letI : TopologicalSpace (hZeroAlgebra E).T := JetQuotient.quotientTopology (boundariesZero E)
  letI : TopologicalSpace Λ := (adicBasis 𝓂 Λ).topology
  have hf : Continuous (F.f : (DegreeZero q → k) → Λ) := F.cont
  have hg : Continuous (originalZeroArrayAsDegreeZero (k:=k) (q:=q)) :=
    originalZeroArrayAsDegreeZero_continuous
  have h := hf.comp hg
  change Continuous (α : (hZeroAlgebra E).T → Λ)
  apply (JetQuotient.mkQ_quotient (boundariesZero E)).continuous_iff.mpr
  change Continuous (fun y : ZeroArray k q => α ((boundariesZero E).mkQ y))
  have eq : (fun y : ZeroArray k q => α ((boundariesZero E).mkQ y)) =
      (fun y => F.f (originalZeroArrayAsDegreeZero y)) := by
    funext y
    have hy := read (originalZeroArrayAsDegreeZero y)
    rw [ordinaryZeroCoefficients_originalZeroArrayAsDegreeZero] at hy
    exact hy
  rw [eq]
  exact h

theorem OriginalArrow.actualHZero_marked_of_read
    (F : OriginalArrow R E v) (α : (hZeroAlgebra E).T ≃ₐ[k] Λ)
    (read : ∀ x : DegreeZero q → k,
      α ((boundariesZero E).mkQ (ordinaryZeroCoefficients x)) = F.f x) :
    ∀ i, α ((boundariesZero E).mkQ (degreeProjection 0 (chart.values (vertex i)))) = v i := by
  intro i
  have hi := (read (restrictZero (chart.values (vertex i)))).trans (F.marked i)
  rw [ordinaryZeroCoefficients_restrict] at hi
  exact hi

#print axioms ordinaryZeroCoefficients_originalZeroArrayAsDegreeZero
#print axioms originalZeroArrayAsDegreeZero_continuous
#print axioms OriginalArrow.actualHZero_continuous_of_read
#print axioms OriginalArrow.actualHZero_marked_of_read
end HigherReconstruction.PCDual.GZ.Literal
end
