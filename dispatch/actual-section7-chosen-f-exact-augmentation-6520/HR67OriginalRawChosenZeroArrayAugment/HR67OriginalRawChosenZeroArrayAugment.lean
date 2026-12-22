import HigherReconstruction.HR67OriginalRawChosenPCEmptyCoordinate
import HigherReconstruction.HR67OriginalRawChosenZeroArrayValue
import HigherReconstruction.HR67GZOriginalFirstLengthFactorization

/-! The original F's augmentation square on every actual degree-zero
representative, independently of any assertion about the kernel of the
length-one cut. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open PCDual PCDual.Unbounded PCDual.Joint PCDual.Ordinary PCDual.GZ PCDual.GZ.Literal PCTensor
open CompletedFiltration CompletedQuotient CompletedGinzburg
open scoped Classical
variable {k R M J : Type} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [Module.Finite R M]
  [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
  [FiniteDimensional k (R ⧸ IsLocalRing.maximalIdeal R)]
  {a : M ≃ₗ[R] ∀ _ : Unit, M}
  (D : EndAugmented (k:=k) (V:=Unit) (N:=fun _ : Unit => M) a)
  {q : GradedQuiver (Option Unit) J} (E : CoefficientDifferential (k:=k) (PCDual.GZ.gamma q))

local notation "Γq" => (PCDual.GZ.gamma q)
local notation "V₀" => (ZeroArray k (PCDual.GZ.gamma q))
variable (F : (Raw.forget (Canonical.start R ((Standard.C R M).data k))).data.Hom
  (Raw.forget (E.differential.pc none)).data)

theorem originalRawChosenZeroArrayValue_augment_fromPCEmpty (x : V₀) :
    D.π (originalRawChosenZeroArrayValue E F x) = originalNativeZeroAugment x := by
  rw [originalRawChosenZeroArrayValue_read E F x]
  change originalRawChosenPCRead D E F (chart.values.symm (extendLinear 0 x)) = _
  funext i
  rw [originalRawChosenPCRead_emptyCoordinate D E F (chart.values.symm (extendLinear 0 x)) i,
    LinearEquiv.apply_symm_apply]
  exact congrFun (project_extend 0 x) (⟨originalNativeEmptyPath Γq i,rfl⟩ : PathDegree Γq 0)

#print axioms originalRawChosenZeroArrayValue_augment_fromPCEmpty
end HigherReconstruction.FiniteQuotient.Recognition
end
