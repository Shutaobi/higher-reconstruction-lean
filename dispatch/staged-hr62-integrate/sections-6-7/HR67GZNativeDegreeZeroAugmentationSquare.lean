import HigherReconstruction.HR67GZOriginalFullPathAugmentationPowers
import HigherReconstruction.HR67GZOriginalFirstLengthFactorization

/-! The degree-zero part of the algebraic square of the augmentation
ideal in the actual full completed path ring. The factors obtained
in the reverse direction are complete degree-zero series with
vanishing augmentation, not finite-support approximations. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal

open CompletedQuotient CompletedGinzburg PCTensor OriginalTensorWords
open scoped Classical BigOperators

universe u
variable {k I J : Type u} [Field k] [Fintype J] (q : GradedQuiver I J)

attribute [local instance] originalFullPathRingInst originalFullPathAlgebraInst

theorem originalNativeDegreeZeroAugmentationSquare_iff (x : ZeroArray k q) :
    (show OriginalFullPathRing k q from extendLinear 0 x) ∈
        (originalFullPathAugmentationIdeal (k:=k) q)^2 ↔
      JetQuotient.cut pathLength 1 x = 0 :=
  (originalFullPathAugmentationIdeal_pow_iff q 2
    (show OriginalFullPathRing k q from extendLinear 0 x)).trans
      (originalNativeFirstLengthCut_zero_iff x).symm

theorem originalNativeDegreeZeroAugmentationSquare_factorization (x : ZeroArray k q) :
    (show OriginalFullPathRing k q from extendLinear 0 x) ∈
        (originalFullPathAugmentationIdeal (k:=k) q)^2 ↔
      ∃ f g : J → ZeroArray k q, (∀ j, originalNativeZeroAugment (f j) = 0) ∧
        (∀ j, originalNativeZeroAugment (g j) = 0) ∧ x = ∑ j : J, zeroMul (f j) (g j) := by
  constructor
  · intro hx
    exact originalNativeFirstLengthCut_factorization x
      ((originalNativeDegreeZeroAugmentationSquare_iff q x).mp hx)
  · rintro ⟨f, g, hf, hg, hx⟩
    apply (originalNativeDegreeZeroAugmentationSquare_iff q x).mpr
    rw [hx, map_sum]
    exact Finset.sum_eq_zero fun j _ =>
      originalNativeZeroMul_firstLength_zero 1 1 (by decide)
        (originalNativeZeroAugment_floor (hf j)) (originalNativeZeroAugment_floor (hg j))

#print axioms originalNativeDegreeZeroAugmentationSquare_iff
#print axioms originalNativeDegreeZeroAugmentationSquare_factorization
end HigherReconstruction.PCDual.GZ.Literal
end
