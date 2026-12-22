import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedScope31

/-! The original, unital dg entry comparison on the whole graded
endomorphism algebra of the exact printed primitive label. Its
quasi-isomorphism is the checked entry embedding's own quasi law. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open CategoryTheory FormalDiagonalHessian MvPowerSeries DiagonalDGA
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


abbrev frozenPrintedLiteralEntryEnd31 := (Tₘ).atLabel Lₚ

def frozenPrintedProbeLiteralEntryEndMap31 :
    Morphism (RingHom.id k) (Endk (algebraMap k (P k I)) Pₚ)
      (frozenPrintedLiteralEntryEnd31 A) :=
  (Z2.entryMap (algebraMap k (P k I)) A.normalized.potential).arrow.algebra Pₚ

theorem frozenPrintedProbeLiteralEntryEndMap_quasi31 :
    DiagonalTower.Quasi (frozenPrintedProbeLiteralEntryEndMap31 A).f :=
  (Z2.entryMap (algebraMap k (P k I)) A.normalized.potential).arrow.checked Pₚ

#print axioms frozenPrintedProbeLiteralEntryEndMap31
#print axioms frozenPrintedProbeLiteralEntryEndMap_quasi31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
