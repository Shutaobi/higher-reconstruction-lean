import HigherReconstruction.DiagonalBRTVFrozenPrintedP0EntryAlphaR31
import HigherReconstruction.DiagonalBRTVFrozenPrintedP0OriginalAlpha31
import HigherReconstruction.DiagonalBRTVOriginalLiteralCokerFunctor31

/-! Original S receives the exact same selected PV alpha followed back
on the printed primitive from the literal matrix cokernel. All maps
are named existing operations; no naturality for an arbitrary route
or model replacement is used. -/

noncomputable section
universe u v
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open FormalDiagonalHessian MvPowerSeries
open HigherReconstruction.Periodic (Cat)
open PointRecovery PointRecovery.Morita
open Axis.MatrixBar.FirstJet
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {D : Type v} [Fintype D] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {O : Type (u+1)} {L : Cat.{u} O} [Cat.Enriched k L] {Z : Cat.DG k L} {K : O}
variable {A : Split k I D} {e : R ≃ₐ[k] Hyp A.potential} (U : Raw A e Z K)
local notation "Pₚ" => (frozenPrintedPrimitiveMF31 A)
local notation "K₀" => (point A.normalized.chart.hb)
local notation "Cₚ" => (rawFrozenPrintedPartCoh31 e)
private abbrev actualFrozenPrintedEntryPart31 (er : R ≃ₐ[k] Hyp A.potential) : Coh R :=
  (Source.presentation A er).entryCok (Z2.fold (frozenPrintedPrimitiveMF31 A))
private abbrev actualFrozenPrintedEntryWhole31 (er : R ≃ₐ[k] Hyp A.potential) : Coh R :=
  (Source.presentation A er).entryCok (Z2.fold (point A.normalized.chart.hb))
local notation "Eₚ" => (actualFrozenPrintedEntryPart31 e)
local notation "E₀" => (actualFrozenPrintedEntryWhole31 e)
set_option maxHeartbeats 750000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

abbrev frozenPrintedFoldEntryCompS31 :
    U.singular.model.dg.Hom (U.singular.coh.atModule Cₚ) (U.singular.coh.atModule Eₚ) 0 :=
  U.singular.coh.fromMap (M := Cₚ) (N := Eₚ) ((Source.presentation A e).isoCok Pₚ).toLinearMap

abbrev frozenPrintedEntryAlphaS31 :
    U.singular.model.dg.Hom (U.singular.coh.atModule E₀)
      (U.singular.coh.atModule (Coh.residue R)) 0 :=
  U.singular.coh.fromMap (M := E₀) (N := Coh.residue R) (frozenPrintedEntryAlphaR31 e)

theorem frozenPrintedEntryAlphaIncS31 (nz : A.potential ≠ 0) :
    U.singular.model.dg.comp (zero_add (0 : ℤ)) (frozenPrintedEntryAlphaS31 U)
      (U.singular.model.dg.comp (zero_add (0 : ℤ))
        (literalCokerHZero31 U (Table.degreeZero (frozenPrintedEntryInc31 A)))
        (frozenPrintedFoldEntryCompS31 U)) =
      U.singular.model.dg.comp (zero_add (0 : ℤ))
        (Table.degreeZero (rawOriginalLiteralAlphaMatch31 U nz).f) (frozenPrintedP0IncS31 U) := by
  rw [literalCokerHZero_cls31 U nz]
  have h := (U.singular.coh.mul (M := Cₚ) (N := Eₚ) (T := E₀)
    ((Source.presentation A e).isoCok Pₚ).toLinearMap ((Source.presentation A e).onLiteralClosedCoker31 (frozenPrintedEntryInc31 A))).symm
  refine (congrArg (fun a => U.singular.model.dg.comp (zero_add (0 : ℤ))
    (frozenPrintedEntryAlphaS31 U) a) h).trans ?_
  refine (U.singular.coh.mul (M := Cₚ) (N := E₀) (T := Coh.residue R) _
    (frozenPrintedEntryAlphaR31 e)).symm.trans ?_
  exact (congrArg (U.singular.coh.fromMap (M := Cₚ) (N := Coh.residue R))
    (frozenPrintedEntryAlphaIncR31 e)).trans (frozenPrintedP0AlphaClass31 U nz).symm

#print axioms frozenPrintedFoldEntryCompS31
#print axioms frozenPrintedEntryAlphaS31
#print axioms frozenPrintedEntryAlphaIncS31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
