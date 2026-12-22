import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedScope31

/-! A strict dg-level read in the original literal MF table, before Σ
or any quotient. The actual entry embedding preserves the printed
retraction, not just its stable class. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open CategoryTheory FormalDiagonalHessian MvPowerSeries
open PointRecovery PointRecovery.Morita Characteristic.Upper
open Axis.MatrixBar.FirstJet
universe u v
variable {k I : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {D : Type v} [Fintype D] (A : Split k I D)
set_option maxHeartbeats 850000
set_option maxRecDepth 4700
set_option synthInstance.maxHeartbeats 155000
local notation "Pₚ" => (frozenPrintedPrimitiveMF31 A)
local notation "K₀" => (point A.normalized.chart.hb)
local notation "Lₚ" => (frozenPrintedPartLabel31 A)
local notation "Lₖ" => (frozenPrintedWholeLabel31 A)
local notation "Tₘ" => (canonicalSigmaPrintedInputTable31 A)

theorem frozenPrintedLiteralEntryRetInc31 :
    (Tₘ).m (zero_add (0:ℤ)) (frozenPrintedEntryRet31 A).val (frozenPrintedEntryInc31 A).val =
      (Tₘ).id Lₚ := by
  let S := frozenPrintedPrimitiveSplit31 A
  let G := (Z2.entryMap (algebraMap k (P k I)) A.normalized.potential).arrow
  exact (G.mul (zero_add (0:ℤ)) S.out S.inn).symm.trans
    ((congrArg ((G.f Pₚ Pₚ).app 0) S.back).trans (G.one Pₚ))

theorem frozenPrintedLiteralEntryRetInc_class31 :
    (Tₘ).comp (zero_add (0:ℤ)) (Table.degreeZero (frozenPrintedEntryRet31 A))
      (Table.degreeZero (frozenPrintedEntryInc31 A)) = (Tₘ).ident Lₚ := by
  let j := frozenPrintedEntryInc31 A
  let p := frozenPrintedEntryRet31 A
  let id : (Tₘ).ZMap Lₚ Lₚ 0 := ⟨(Tₘ).id Lₚ,(Tₘ).closed Lₚ⟩
  have h : (Tₘ).zcomp (zero_add (0:ℤ)) p j = id :=
    Subtype.ext (frozenPrintedLiteralEntryRetInc31 A)
  exact ((Tₘ).comp_cls (zero_add (0:ℤ)) p j).trans (congrArg Table.degreeZero h)

#print axioms frozenPrintedLiteralEntryRetInc31
#print axioms frozenPrintedLiteralEntryRetInc_class31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
