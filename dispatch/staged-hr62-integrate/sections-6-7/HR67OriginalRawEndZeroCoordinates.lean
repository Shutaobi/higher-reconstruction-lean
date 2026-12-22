import HigherReconstruction.HR67RawDegreeZeroFactor
import HigherReconstruction.GZLiteralZeroTheorem

/-! The actual original degree-zero restriction/inflation, and the
same chosen pre-deletion comparison into Canonical.start. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor
open CompletedPathProduct (wordDegree)
open Ordinary Unbounded Joint
open scoped Classical
universe u
variable {k I J : Type u} [Field k] {q : GradedQuiver I J}

def originalNativeDegreeZeroInflate :
    (DegreeZero q → k) →ₗ[k] Dual k (Test k I J q) :=
  chart.values.symm.toLinearMap.comp zeroExtend

theorem originalNativeDegreeZeroInflate_restrict
    (E : CoefficientDifferential (k:=k) q) (x : Dual k (Test k I J q)) :
    originalNativeDegreeZeroInflate (restrictZero (chart.values x)) =
      transpose (E.discreteModel.proj 0) x := by
  apply chart.values.injective
  funext p
  change chart.values (chart.values.symm (zeroExtend (restrictZero (chart.values x)))) p =
    chart.values (transpose (E.discreteModel.proj 0) x) p
  rw [LinearEquiv.apply_symm_apply, chart_test, transpose_apply]
  change zeroExtend (restrictZero (chart.values x)) p =
    x (pick k I J q 0 (test k I J q p))
  rw [pick_test]
  change (if h : wordDegree q p.arrows = 0 then
      restrictZero (chart.values x) (⟨p,h⟩ : DegreeZero q) else 0) =
    x (if degree I J q p = 0 then test k I J q p else 0)
  by_cases hp : wordDegree q p.arrows = 0
  · have hd : degree I J q p = 0 := by simp [degree, hp]
    rw [dif_pos hp, if_pos hd]
    exact chart_test x p
  · have hd : degree I J q p ≠ 0 := by
      intro h
      apply hp
      unfold degree at h
      omega
    rw [dif_neg hp, if_neg hd, map_zero]

variable {R Λ : Type u} [CommRing R] [Algebra k R] [Ring Λ] [Algebra k Λ]
  [Algebra R Λ] [IsScalarTower k R Λ] [IsNoetherianRing R] [IsLocalRing R]
  [Module.Finite R Λ] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
  [FiniteDimensional k (R ⧸ IsLocalRing.maximalIdeal R)]
  (R) (X : HAdjoin.Data k Λ)

/-- The weak arrow actually supplied before deleting e equals its read on
the original zero-degree coordinates, not just on a dense polynomial span. -/
theorem originalRawEndArrow_factors_originalDegreeZero
    (E : CoefficientDifferential (k:=k) q) (e : I)
    (F : (Raw.forget (Canonical.start R X)).data.Hom (Raw.forget (E.differential.pc e)).data)
    (x : Dual k (Test k I J q)) :
    F.f.f (originalNativeDegreeZeroInflate (restrictZero (chart.values x))) = F.f.f x := by
  rw [originalNativeDegreeZeroInflate_restrict E x]
  exact rawArrow_factors_degreeZero (start_single R X) F x

#print axioms originalNativeDegreeZeroInflate_restrict
#print axioms originalRawEndArrow_factors_originalDegreeZero
end HigherReconstruction.PCDual.GZ.Literal
end
