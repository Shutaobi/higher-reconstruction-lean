import HigherReconstruction.HR67GZCanonicalArrowHZeroReads
import HigherReconstruction.HR67GZWeakFromMarkedModel

/-! The direct canonical arrow induces the chosen original H⁰ map and
is weak for the same marked model. The model zigzag is an independent
input; it is not rebuilt from the arrow whose weakness is concluded. -/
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

theorem canonicalHZeroCoefficientArrow_onH_zero_bijective :
    Function.Bijective
      ((wholeMap (canonicalHZeroCoefficientArrow R X E v α cont marked free total).chain).onH 0) := by
  let F := canonicalHZeroCoefficientArrow R X E v α cont marked free total
  let C := originalLambdaHZeroEquiv R X
  let θ := (nativeGZHZeroEquiv E).trans (α.toLinearEquiv.trans C.symm)
  have hx (x : (whole E.discreteModel.pc).H 0) : (wholeMap F.chain).onH 0 x = θ x := by
    apply C.injective
    exact (canonicalHZeroCoefficientArrow_onH_zero_read R X E v α cont marked free total x).trans
      (C.apply_symm_apply (α (nativeGZHZeroEquiv E x))).symm
  change Function.Bijective ((wholeMap F.chain).onH 0)
  constructor
  · intro x y h
    exact θ.injective ((hx x).symm.trans (h.trans (hx y)))
  · intro y
    obtain ⟨x, h⟩ := θ.surjective y
    exact ⟨x, (hx x).trans h⟩

theorem canonicalHZeroCoefficientArrow_quasiIso
    (model : Raw.Zigzag (Raw.forget (Canonical.start R X)) (Raw.forget (E.differential.pc e))) :
    QuasiIso (canonicalHZeroCoefficientArrow R X E v α cont marked free total).chain :=
  CoefficientArrow.quasiIso_of_zero_of_marked_model R X
    (canonicalHZeroCoefficientArrow R X E v α cont marked free total) model
    (canonicalHZeroCoefficientArrow_onH_zero_bijective R X E v α cont marked free total)

#print axioms canonicalHZeroCoefficientArrow_onH_zero_bijective
#print axioms canonicalHZeroCoefficientArrow_quasiIso
end HigherReconstruction.PCDual.GZ.Literal
end
