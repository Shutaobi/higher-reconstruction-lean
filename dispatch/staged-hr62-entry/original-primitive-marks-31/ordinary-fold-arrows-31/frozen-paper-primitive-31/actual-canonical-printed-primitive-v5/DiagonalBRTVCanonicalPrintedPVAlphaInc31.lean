import HigherReconstruction.DiagonalBRTVLiterallyFoldedPV31
import HigherReconstruction.DiagonalBRTVActualSYReferenceSingularity31
import HigherReconstruction.DiagonalBRTVFrozenPrintedP0EntryAlphaR31

/-! Canonical coherent projection of the unchanged printed primitive
and the actual even-projection augmentation. This uses the actual
R-linear identity before q and no earlier Raw/old PV assumption. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open FormalDiagonalHessian MvPowerSeries
open PointRecovery PointRecovery.Morita
open Axis.MatrixBar.FirstJet SYStalk.OmegaCup31
universe u v
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {D : Type v} [Fintype D] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {A : Split k I D} (e : R ≃ₐ[k] Hyp A.potential)
local notation "K₀" => (point A.normalized.chart.hb)
local notation "Pₚ" => (frozenPrintedPrimitiveMF31 A)
local notation "Cₚ" => (rawFrozenPrintedPartCoh31 e)
private abbrev printedCanonicalEntryPart31 (e : R ≃ₐ[k] Hyp A.potential) : Coh R :=
  (Source.presentation A e).entryCok (Z2.fold (frozenPrintedPrimitiveMF31 A))
private abbrev printedCanonicalEntryWhole31 (e : R ≃ₐ[k] Hyp A.potential) : Coh R :=
  (Source.presentation A e).entryCok (Z2.fold (point A.normalized.chart.hb))
local notation "Eₚ" => (printedCanonicalEntryPart31 e)
local notation "E₀" => (printedCanonicalEntryWhole31 e)
private abbrev printedCanonicalSY31 (k : Type u) [Field k] (R : Type u)
    [CommRing R] [Algebra k R] := actualSYReferenceSingularity31 k (R:=R)
local notation "Sₒ" => (printedCanonicalSY31 k R)
set_option maxHeartbeats 1250000
set_option maxRecDepth 4700
set_option synthInstance.maxHeartbeats 155000

theorem canonicalPrintedPVAlphaInc31 :
    (Sₒ).model.dg.comp (zero_add (0:ℤ))
      ((Sₒ).coh.fromMap (M:=E₀) (N:=Coh.residue R)
        ((Source.presentation A e).foldedPVEntryArrow31 A.normalized.chart.h A.normalized.chart.hb))
      ((Sₒ).model.dg.comp (zero_add (0:ℤ))
        ((Sₒ).coh.fromMap (M:=Eₚ) (N:=E₀)
          ((Source.presentation A e).onLiteralClosedCoker31 (frozenPrintedEntryInc31 A)))
        ((Sₒ).coh.fromMap (M:=Cₚ) (N:=Eₚ) ((Source.presentation A e).isoCok Pₚ).toLinearMap)) =
    (Sₒ).coh.fromMap (M:=Cₚ) (N:=Coh.residue R)
      (((Source.presentation A e).comparison A.normalized.chart.h A.normalized.chart.hb).comp
        (frozenPrintedP0IncR31 e)) := by
  let s := Source.presentation A e
  let q := (Sₒ).coh
  let i : (Cₚ).M →ₗ[R] (Eₚ).M := (s.isoCok Pₚ).toLinearMap
  let j : (Eₚ).M →ₗ[R] (E₀).M := s.onLiteralClosedCoker31 (frozenPrintedEntryInc31 A)
  let f : (E₀).M →ₗ[R] (Coh.residue R).M :=
    s.foldedPVEntryArrow31 A.normalized.chart.h A.normalized.chart.hb
  have hj := (q.mul (M:=Cₚ) (N:=Eₚ) (T:=E₀) i j).symm
  have hR : f.comp (j.comp i) =
      (s.comparison A.normalized.chart.h A.normalized.chart.hb).comp (frozenPrintedP0IncR31 e) :=
    frozenPrintedEntryAlphaIncR31 e
  exact (congrArg (fun z => (Sₒ).model.dg.comp (zero_add (0:ℤ))
    (q.fromMap (M:=E₀) (N:=Coh.residue R) f) z) hj).trans
    ((q.mul (M:=Cₚ) (N:=E₀) (T:=Coh.residue R) (j.comp i) f).symm.trans
      (congrArg (q.fromMap (M:=Cₚ) (N:=Coh.residue R)) hR))

omit [IsLocalRing R] in
theorem canonicalPrintedP0RetInc31 :
    (Sₒ).model.dg.comp (zero_add (0:ℤ))
      ((Sₒ).coh.fromMap (M:=rawFrozenPrintedWholeCoh31 e) (N:=Cₚ) (frozenPrintedP0RetR31 e))
      ((Sₒ).coh.fromMap (M:=Cₚ) (N:=rawFrozenPrintedWholeCoh31 e) (frozenPrintedP0IncR31 e)) =
    (Sₒ).model.dg.ident ((Sₒ).coh.atModule Cₚ) := by
  rw [← (Sₒ).coh.mul, frozenPrintedP0RetIncR31, (Sₒ).coh.one]

#print axioms canonicalPrintedPVAlphaInc31
#print axioms canonicalPrintedP0RetInc31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
