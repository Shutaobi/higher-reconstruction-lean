import HigherReconstruction.HR67GZNativeDegreeZeroAugmentationSquare
import HigherReconstruction.HR67OriginalRawChosenZeroArrayAugment
import HigherReconstruction.HR67OriginalEndRadicalSquareProduct

/-! The algebraic source augmentation square maps into the actual
radical square of the same augmented End, through the H⁰ equivalence
of that very Raw weak arrow. This needs neither a chosen arrow basis
nor an identification with a given single-curve presentation. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition

open Standard IsLocalRing
open PCDual PCDual.Unbounded PCDual.Joint PCDual.Ordinary PCDual.GZ PCDual.GZ.Literal PCTensor
open CompletedQuotient CompletedGinzburg PCDual.GZ.AdicRadical PCDual.GZ.OriginalTensorWords
open scoped Classical BigOperators

attribute [local instance] originalFullPathRingInst originalFullPathAlgebraInst

variable {k R M J : Type} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [Module.Finite R M]
    [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
    [FiniteDimensional k (R ⧸ maximalIdeal R)] [Fintype J]
    {a : M ≃ₗ[R] ∀ _ : Unit, M}
    (D : EndAugmented (k:=k) (V:=Unit) (N:=fun _ : Unit => M) a)
    {q : GradedQuiver (Option Unit) J}
    (E : CoefficientDifferential (k:=k) (PCDual.GZ.gamma q))
    (F : (Raw.forget (Canonical.start R ((Standard.C R M).data k))).data.Hom
      (Raw.forget (E.differential.pc none)).data)

include D in
theorem originalRawChosenHZero_mem_radicalSquare_of_sourceAugSquare
    (x : ZeroArray k (PCDual.GZ.gamma q))
    (hx : (show OriginalFullPathRing k (PCDual.GZ.gamma q) from extendLinear 0 x) ∈
      (originalFullPathAugmentationIdeal (k:=k) (PCDual.GZ.gamma q))^2) :
    originalRawChosenHZeroEquiv E F ((boundariesZero E).mkQ x) ∈
      (radical (Module.End R (R × M)))^2 := by
  have hmem (z : ZeroArray k (PCDual.GZ.gamma q))
      (hz : originalNativeZeroAugment z = 0) :
      originalRawChosenZeroArrayValue E F z ∈ radical (Module.End R (R × M)) := by
    rw [← D.kernel]
    change D.π (originalRawChosenZeroArrayValue E F z) = 0
    exact (originalRawChosenZeroArrayValue_augment_fromPCEmpty D E F z).trans hz
  obtain ⟨f, g, hf, hg, hfg⟩ :=
    (originalNativeDegreeZeroAugmentationSquare_factorization (PCDual.GZ.gamma q) x).mp hx
  change originalRawChosenZeroArrayValue E F x ∈ (radical (Module.End R (R × M)))^2
  rw [hfg, map_sum, originalEndRadicalSquare_eq_mul R M]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [originalRawChosenZeroArrayValue_mul E F]
  exact Ideal.mul_mem_mul (hmem (f j) (hf j)) (hmem (g j) (hg j))

#print axioms originalRawChosenHZero_mem_radicalSquare_of_sourceAugSquare
end HigherReconstruction.FiniteQuotient.Recognition
end
