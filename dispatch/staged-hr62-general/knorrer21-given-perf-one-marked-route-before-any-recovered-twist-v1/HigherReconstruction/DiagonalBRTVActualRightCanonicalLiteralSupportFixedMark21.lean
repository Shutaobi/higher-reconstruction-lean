import HigherReconstruction.DiagonalBRTVGivenPerfTwistedLiteralHullImage21
import HigherReconstruction.DiagonalBRTVCanonicalRightChartLiteralConnector21

/-! Fix the actual right supported restriction of the original
constructed Coker route once, before the left twist is chosen. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open FormalDiagonalHessian DiagonalMixed PointRecovery.Morita
open Axis.MatrixBar.FirstJet Fibre
universe u w
variable {k J : Type u} [Field k] [CharZero k] [Fintype J] [DecidableEq J]
variable {D' : Type w} [Fintype D']
variable {R' : Type u} [CommRing R'] [Algebra k R'] [IsLocalRing R']
local notation "T₀" => actualSYReferenceSingularity31 k (R:=R')

theorem actualRightCanonicalLiteralSupport_fixedMark21
    (B : Split k J D') (e' : R' ≃ₐ[k] Hyp B.potential) (nz' : B.potential ≠ 0)
    (M : ConstructedProjectiveQuartetInputs31 (F:=B.normalized.potential)
      (Source.presentation B e')) :
    ∃ qR : Route (actualRightChartPrintedHull21 B.normalized.chart.hb) (T₀).supported,
      qR.carries (actualRightChartPrintedHullPoint21 B.normalized.chart.hb)
        (Singularity.supportedResidueLabel31 (T₀)) := by
  let C := (ordinary B.normalized.potential).model
  let K₁ := nativeAllKoszulPrintedPointLabel31 B.normalized.chart.hb
  let τ : Route C (T₀).model :=
    actualConstructedProjectiveCokerSmallRoute31 (Source.presentation B e') M.Q
      (Source.regular_fibre B nz') M.drinfeld M.lifting M.allPerfect
      M.cw M.d M.cardEq M.cover M.onto
  have hκ : τ.carries K₁ (T₀).residue :=
    actualConstructedProjectivePrinted_carries31
      (Source.presentation B e') M.Q (Source.regular_fibre B nz')
      M.drinfeld M.lifting M.allPerfect M.cw M.d M.cardEq M.cover M.onto
      B.normalized.chart.h B.normalized.chart.hb (B.preserves_nonzero nz')
  obtain ⟨qR,hR⟩ := Slice.restrict_carries_allPairs21 τ (C.dg.Hull K₁)
    ((T₀).model.dg.Hull (T₀).residue) (fun _ _ h => τ.hull_iff hκ h)
  exact ⟨qR,hR ⟨K₁,Table.Hull.base⟩ (Singularity.supportedResidueLabel31 (T₀)) hκ⟩

#print axioms actualRightCanonicalLiteralSupport_fixedMark21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
