import HigherReconstruction.PaperJoins.Sec051PeifferKernelEquiv
import HigherReconstruction.PaperJoins.Sec051OriginalSyzygyQuotient
import HigherReconstruction.PeifferFullBoth
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OriginalStableCoefficientPC
open scoped TensorProduct
open HigherReconstruction.OriginalSyzygyQuotientPC
universe u
/-- The same verified quotient, kept as an abbreviation so that the ordinary quotient
instances are visible after k is introduced. There is no change of relation. -/
abbrev stableHomModel (T X N : Type u) [CommRing T] [AddCommGroup X] [Module T X]
    [AddCommGroup N] [Module T N] :=
  (X →ₗ[T] N) ⧸ LinearMap.range (E T X N)

theorem stableHomModel_eq (T X N : Type u) [CommRing T] [AddCommGroup X] [Module T X]
    [AddCommGroup N] [Module T N] :
    stableHomModel T X N = HigherReconstruction.OriginalSyzygyQuotientPC.stableHom T X N := rfl

variable (R M : Type u) [CommRing R] [AddCommGroup M] [Module R M]

theorem originalEvaluation_eq :
    OriginalColumnRowPC.tensorEvaluation R M = E R M M := by
  apply LinearMap.ext
  intro t
  refine TensorProduct.induction_on t ?_ ?_ ?_
  · simp only [map_zero]
  · intro v φ
    apply LinearMap.ext
    intro x
    rw [OriginalColumnRowPC.tensorEvaluation_pure, E_tmul]
  · intro t t' h h'
    simp only [map_add, h, h']

variable (k : Type u) [Field k] [Algebra k R] [Module k M] [IsScalarTower k R M]

private def sameEvalKernel : LinearMap.ker ((OriginalColumnRowPC.tensorEvaluation R M).restrictScalars k)
    ≃ₗ[k] LinearMap.ker (E R M M) where
  toFun t := ⟨t.val, by
    change E R M M t.val = 0
    rw [← originalEvaluation_eq R M]
    exact t.property⟩
  invFun t := ⟨t.val, by
    change OriginalColumnRowPC.tensorEvaluation R M t.val = 0
    rw [originalEvaluation_eq R M]
    exact t.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {I : Type u} [Fintype I]

def originalStableCoefficient (p : (I → R) →ₗ[R] M) (hp : Function.Surjective p) :
    LinearMap.ker (OriginalColumnRowPC.wordsPC k R M).bd ≃ₗ[k]
      stableHomModel R M (LinearMap.ker p) :=
  let B : Module.Basis I R (I → R) := Module.Basis.ofEquivFun (LinearEquiv.refl R (I → R))
  let e : stableHomModel R M (LinearMap.ker p) ≃ₗ[R]
      LinearMap.ker (E R M M) := stableEquiv R M B p hp
  (OriginalKernelEquivalencePC.kernelEquiv k R M).trans
    ((sameEvalKernel (R:=R) (M:=M) (k:=k)).trans (e.symm.restrictScalars k))

def originalFullStableCoefficient (p : (I → R) →ₗ[R] M) (hp : Function.Surjective p) :
    HHPrimitive.COS.H (full ((FiniteQuotient.Standard.C R M).data k)) (-1) ≃ₗ[k]
      stableHomModel R M (LinearMap.ker p) :=
  (fullHminus ((FiniteQuotient.Standard.C R M).data k)).symm.trans
    (originalStableCoefficient (R:=R) (M:=M) (k:=k) (I:=I) p hp)

#print axioms originalFullStableCoefficient
#print axioms originalEvaluation_eq
#print axioms originalStableCoefficient
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OriginalStableCoefficientPC
end
