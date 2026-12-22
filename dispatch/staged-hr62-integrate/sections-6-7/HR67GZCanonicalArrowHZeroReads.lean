import HigherReconstruction.HR67GZNativeHZeroEquiv
import HigherReconstruction.HR67OriginalLambdaHZeroEquiv
import HigherReconstruction.HR67GZArrowFromActualHZero

/-! Literal commutative square at degree zero for the actual canonical
marked coefficient arrow. The right-hand algebra equivalence is the very
same α used to define the original Λ-arrow, on its same quotient classes. -/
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
    (E : CoefficientDifferential (k:=k) q) (v : I → Λ)
local notation "𝓂" => IsLocalRing.maximalIdeal R
variable (α : (hZeroAlgebra E).T ≃ₐ[k] Λ)
    (cont : @Continuous _ _ (JetQuotient.quotientTopology (boundariesZero E)) (adicBasis 𝓂 Λ).topology α)
    (marked : ∀ i, α ((boundariesZero E).mkQ (degreeProjection 0 (chart.values (vertex i)))) = v i)
    (free : v e = X.e) (total : (∑ i, v i) = 1)

abbrev canonicalHZeroCoefficientArrow : CoefficientArrow E e (Canonical.start R X) :=
  ((OriginalArrow.ofActualHZero R E v α cont marked).zero X e free total).extend (start_single R X)

theorem canonicalHZeroCoefficientArrow_onH_zero_read (x : (whole E.discreteModel.pc).H 0) :
    originalLambdaHZeroEquiv R X
      ((wholeMap (canonicalHZeroCoefficientArrow R X E v α cont marked free total).chain).onH 0 x) =
      α (nativeGZHZeroEquiv E x) := by
  obtain ⟨z, hz⟩ := ((whole E.discreteModel.pc).Bd 0).mkQ_surjective x
  subst x
  let F := canonicalHZeroCoefficientArrow R X E v α cont marked free total
  change originalLambdaHZeroEquiv R X ((wholeMap F.chain).onH 0 (Submodule.Quotient.mk z)) =
    α (nativeGZHZeroEquiv E (Submodule.Quotient.mk z))
  rw [Compatible.onH_mk, originalLambdaHZeroEquiv_class, nativeGZHZeroEquiv_class]
  change (Canonical.presentation R X).E.symm ((Canonical.presentation R X).E
      ((OriginalArrow.ofActualHZero R E v α cont marked).f (restrictZero (chart.values z.val)))) =
    α ((boundariesZero E).mkQ (degreeProjection 0 (chart.values z.val)))
  exact ((Canonical.presentation R X).E.symm_apply_apply _).trans
    (OriginalArrow.ofActualHZero_reads R E v α cont marked (chart.values z.val))

def nativeGZVertexZeroCycle (i : I) : (whole E.discreteModel.pc).Z 0 := by
  have hi : vertex (k:=k) (q:=q) i ∈ E.discreteModel.pc.C 0 := E.differential.vertex_graded i
  refine ⟨vertex i, hi, Submodule.mem_top, ?_⟩
  change E.discreteModel.pc.d (vertex i) ∈ (⊥ : Submodule k _)
  exact Submodule.mem_bot.mpr
    (E.discreteModel.pc_nonpos (by decide : (0 : ℤ) < 0 + 1) (E.discreteModel.pc.shift hi))

theorem canonicalHZeroCoefficientArrow_onH_zero_vertex (i : I) :
    originalLambdaHZeroEquiv R X
      ((wholeMap (canonicalHZeroCoefficientArrow R X E v α cont marked free total).chain).onH 0
        (Submodule.Quotient.mk (nativeGZVertexZeroCycle E i))) = v i := by
  rw [canonicalHZeroCoefficientArrow_onH_zero_read, nativeGZHZeroEquiv_class]
  exact marked i

#print axioms canonicalHZeroCoefficientArrow_onH_zero_read
#print axioms canonicalHZeroCoefficientArrow_onH_zero_vertex
end HigherReconstruction.PCDual.GZ.Literal
end
