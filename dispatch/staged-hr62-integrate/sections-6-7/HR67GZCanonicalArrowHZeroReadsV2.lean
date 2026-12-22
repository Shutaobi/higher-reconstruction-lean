import HigherReconstruction.HR67GZCanonicalArrowNativeMaps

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

private theorem nativeGZActualZero_mkQ_onto :
    Function.Surjective ((whole (nativeGZSourcePC E)).Bd 0).mkQ := by
  let V : Type u := ↥((whole (nativeGZSourcePC E)).Z 0)
  letI : AddCommGroup V := inferInstanceAs (AddCommGroup ↥((whole (nativeGZSourcePC E)).Z 0))
  letI : Module k V := inferInstanceAs (Module k ↥((whole (nativeGZSourcePC E)).Z 0))
  let P : Submodule k V := (whole (nativeGZSourcePC E)).Bd 0
  exact P.mkQ_surjective

theorem canonicalHZeroCoefficientArrow_onH_zero_read (x : (whole (nativeGZSourcePC E)).H 0) :
    originalLambdaHZeroEquiv R X
      (canonicalHZeroCoefficientArrow_zeroMap R X E v α cont marked free total x) =
        α (nativeGZHZeroEquiv E x) := by
  obtain ⟨z, rfl⟩ := nativeGZActualZero_mkQ_onto E x
  rw [canonicalHZeroCoefficientArrow_zeroMap_mk, originalLambdaHZeroEquiv_class,
    nativeGZHZeroEquiv_class]
  change (Canonical.presentation R X).E.symm
      ((canonicalHZeroCoefficientArrow_chain R X E v α cont marked free total).f z.val) =
    α ((boundariesZero E).mkQ (degreeProjection 0 (chart.values z.val)))
  rw [canonicalHZeroCoefficientArrow_chain_read, LinearEquiv.symm_apply_apply]
  exact OriginalArrow.ofActualHZero_reads R E v α cont marked (chart.values z.val)

def nativeGZVertexZeroCycle (i : I) : (whole (nativeGZSourcePC E)).Z 0 := by
  have hi : vertex (k:=k) (q:=q) i ∈ E.discreteModel.pc.C 0 := E.differential.vertex_graded i
  refine ⟨vertex i, hi, Submodule.mem_top, ?_⟩
  change E.discreteModel.pc.d (vertex i) ∈ (⊥ : Submodule k _)
  exact (Submodule.mem_bot k).mpr
    (E.discreteModel.pc_nonpos (by decide : (0 : ℤ) < 0 + 1) (E.discreteModel.pc.shift hi))

theorem canonicalHZeroCoefficientArrow_onH_zero_vertex (i : I) :
    originalLambdaHZeroEquiv R X
      (canonicalHZeroCoefficientArrow_zeroMap R X E v α cont marked free total
        (Submodule.Quotient.mk (nativeGZVertexZeroCycle E i))) = v i := by
  rw [canonicalHZeroCoefficientArrow_onH_zero_read R X E v α cont marked free total,
    nativeGZHZeroEquiv_class]
  exact marked i

#print axioms canonicalHZeroCoefficientArrow_onH_zero_read
#print axioms canonicalHZeroCoefficientArrow_onH_zero_vertex
end HigherReconstruction.PCDual.GZ.Literal
end
