import HigherReconstruction.HR67OriginalRawChosenPCEmptyCoordinate
import HigherReconstruction.HR67OriginalRawChosenFirstLengthRadicalSquare

/-! The original F's augmentation square on every actual degree-zero
representative. This supplies the exact argument of the unchanged
radical-square statement. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open Standard IsLocalRing
open PCDual PCDual.Unbounded PCDual.Joint PCDual.Ordinary PCDual.GZ PCDual.GZ.Literal PCTensor
open CompletedFiltration CompletedQuotient CompletedGinzburg Moser PCDual.GZ.AdicRadical
open scoped Classical
universe u
variable {k R M J : Type u} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [Module.Finite R M]
  [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
  [FiniteDimensional k (R ⧸ maximalIdeal R)]
  {a : M ≃ₗ[R] ∀ _ : Unit, M}
  (D : EndAugmented (k:=k) (V:=Unit) (N:=fun _ : Unit => M) a)
  {q : GradedQuiver (Option Unit) J} (E : CoefficientDifferential (k:=k) (PCDual.GZ.gamma q))

local notation "Γq" => (PCDual.GZ.gamma q)
local notation "Λ" => Module.End R (R × M)
local notation "X" => (C R M).data k
local notation "V₀" => (ZeroArray k (PCDual.GZ.gamma q))
variable (F : (Raw.forget (Canonical.start R X)).data.Hom (Raw.forget (E.differential.pc none)).data)

theorem originalRawChosenZeroArrayValue_augment (x : V₀) :
    D.π (originalRawChosenZeroArrayValue E F x) = originalNativeZeroAugment x := by
  rw [originalRawChosenZeroArrayValue_read E F x]
  change originalRawChosenPCRead D E F (chart.values.symm (extendLinear 0 x)) = _
  funext i
  rw [originalRawChosenPCRead_emptyCoordinate D E F (chart.values.symm (extendLinear 0 x)) i,
    LinearEquiv.apply_symm_apply]
  exact congrFun (project_extend 0 x) (⟨originalNativeEmptyPath Γq i,rfl⟩ : PathDegree Γq 0)

/-- No separate hypothesis of augmentation preservation on this cut;
only the original marked Raw comparison and the original signed
normal differential hypotheses themselves remain. -/
theorem originalRawChosenFirstLengthCut_zero_iff_actual_radicalSquare [Fintype J]
    (W : Series k J) (normal : Normal q W)
    (rev : ∀ a p, E.d (single (q:=q) (q.dst a) [reverse a]) p = gradient q W a p)
    (timeRows : ∀ i p, E.d (single (q:=q) i [time i]) p = bracket q k Finset.univ i p)
    (z : Λ) :
    originalRawChosenFirstLengthCut E W normal rev timeRows F z = 0 ↔ z ∈ (radical Λ)^2 :=
  originalRawChosenFirstLengthCut_zero_iff_radicalSquare E W normal rev timeRows F D
    (originalRawChosenZeroArrayValue_augment D E F) z

#print axioms originalRawChosenZeroArrayValue_augment
#print axioms originalRawChosenFirstLengthCut_zero_iff_actual_radicalSquare
end HigherReconstruction.FiniteQuotient.Recognition
end
