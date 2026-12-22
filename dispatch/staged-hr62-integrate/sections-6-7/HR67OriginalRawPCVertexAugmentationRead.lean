import HigherReconstruction.HR67GZOriginalAugmentationLengthOneProduct
import HigherReconstruction.HR67OriginalRawChosenPCEmptyCoordinate

/-! The original full PC augmentation square, independent of the
split scalar section proof on the same arrow. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition

open Standard IsLocalRing
open PCDual PCDual.Unbounded PCDual.Joint PCDual.Ordinary PCDual.GZ PCDual.GZ.Literal PCTensor
open CompletedFiltration CompletedQuotient CompletedGinzburg
open PCDual.GZ.OriginalTensorWords
open scoped Classical BigOperators

variable {k R M J : Type} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [Module.Finite R M]
    [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
    [FiniteDimensional k (R ⧸ maximalIdeal R)]
    {a : M ≃ₗ[R] ∀ _ : Unit, M}
    (D : EndAugmented (k:=k) (V:=Unit) (N:=fun _ : Unit => M) a)
    {q : GradedQuiver (Option Unit) J}
    (E : CoefficientDifferential (k:=k) (PCDual.GZ.gamma q))
    (F : (Raw.forget (Canonical.start R ((C R M).data k))).data.Hom
      (Raw.forget (E.differential.pc none)).data)

theorem originalRawSingleCurve_preserves_pcAugment
    (x : Dual k (Test k (Option Unit) (Letter (Option Unit) J) (PCDual.GZ.gamma q))) :
    D.pcRead (F.f.f x) = originalNativeZeroAugment (degreeProjection 0 (chart.values x)) := by
  funext i
  have h := originalRawChosenPCRead_emptyCoordinate D E F x i
  change D.pcRead (F.f.f x) i =
    chart.values x (originalNativeEmptyPath (PCDual.GZ.gamma q) i) at h
  exact h.trans
    (originalNativeZeroAugment_projection_read (PCDual.GZ.gamma q) (chart.values x) i).symm

#print axioms originalRawSingleCurve_preserves_pcAugment
end HigherReconstruction.FiniteQuotient.Recognition
end
