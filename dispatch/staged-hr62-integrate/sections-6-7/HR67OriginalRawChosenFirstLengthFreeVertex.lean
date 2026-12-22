import HigherReconstruction.HR67OriginalRawChosenFreeVertexValue
import HigherReconstruction.HR67OriginalRawChosenFirstLengthRadicalSquare

/-! The actual first-length read of the marked free idempotent is
the literal truncated native vertex. No change of vertex lift,
conjugation or different pre-deletion presentation is involved. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open PCDual PCDual.Unbounded PCDual.Joint PCDual.Ordinary PCDual.GZ PCDual.GZ.Literal PCTensor
open CompletedFiltration CompletedQuotient CompletedGinzburg Moser
open scoped Classical
variable {k R M J : Type} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [Module.Finite R M]
  [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
  [FiniteDimensional k (R ⧸ IsLocalRing.maximalIdeal R)] [Fintype J]
  {q : GradedQuiver (Option Unit) J} (E : CoefficientDifferential (k:=k) (PCDual.GZ.gamma q))
  (W : Series k J) (normal : Normal q W)
  (rev : ∀ a p, E.d (single (q:=q) (q.dst a) [reverse a]) p = gradient q W a p)
  (timeRows : ∀ i p, E.d (single (q:=q) i [time i]) p = bracket q k Finset.univ i p)

local notation "Γq" => (PCDual.GZ.gamma q)
variable (F : (Raw.forget (Canonical.start R ((Standard.C R M).data k))).data.Hom
  (Raw.forget (E.differential.pc none)).data)
local notation "cut₁" => (originalRawChosenFirstLengthCut E W normal rev timeRows F)

theorem originalRawChosenFirstLengthCut_freeVertex :
    cut₁ (Standard.C R M).e = originalNativeFirstVertexJet k Γq none := by
  let w : ZeroArray k Γq := originalNativeZeroVertexCoeffs k Γq none
  have h : originalRawChosenZeroArrayValue E F w = (Standard.C R M).e :=
    originalRawChosenZeroArrayValue_freeVertex E F
  calc
    _ = cut₁ (originalRawChosenZeroArrayValue E F w) := congrArg cut₁ h.symm
    _ = JetQuotient.cut (pathLength (q:=Γq)) 1 w :=
      originalRawChosenFirstLengthCut_value E W normal rev timeRows F w
    _ = originalNativeFirstVertexJet k Γq none := rfl

#print axioms originalRawChosenFirstLengthCut_freeVertex
end HigherReconstruction.FiniteQuotient.Recognition
