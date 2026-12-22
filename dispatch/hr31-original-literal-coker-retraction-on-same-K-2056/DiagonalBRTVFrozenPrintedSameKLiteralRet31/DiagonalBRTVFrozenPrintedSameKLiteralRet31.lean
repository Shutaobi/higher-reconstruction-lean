import HigherReconstruction.DiagonalBRTVFrozenPrintedP0FoldEntry31
import HigherReconstruction.DiagonalBRTVFrozenPrintedSameKClosed31
import HigherReconstruction.DiagonalBRTVOriginalLiteralCokerFunctor31

/-! The other original printed generator p is the literal entry coker map
between the inherited coordinate equivalences; following it back from
κ uses the exact same chosen PV alpha inverse as the stitch, not a new
ordinary inverse R-map. -/

noncomputable section
universe u v
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open FormalDiagonalHessian MvPowerSeries
open HigherReconstruction.Periodic (Cat)
open PointRecovery PointRecovery.Morita
open Axis.MatrixBar.FirstJet
open DiagonalClasses (cls_pick)
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {D : Type v} [Fintype D] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {O : Type (u+1)} {L : Cat.{u} O} [Cat.Enriched k L] {Z : Cat.DG k L} {K : O}
variable {A : Split k I D} {e : R ≃ₐ[k] Hyp A.potential} (U : Raw A e Z K)
local notation "Pₚ" => (frozenPrintedPrimitiveMF31 A)
local notation "K₀" => (point A.normalized.chart.hb)
local notation "Cₚ" => (rawFrozenPrintedPartCoh31 e)
local notation "C₀" => (rawFrozenPrintedWholeCoh31 e)
private abbrev frozenPrintedRetEntryPart31 (er : R ≃ₐ[k] Hyp A.potential) : Coh R :=
  (Source.presentation A er).entryCok (Z2.fold (frozenPrintedPrimitiveMF31 A))
private abbrev frozenPrintedRetEntryWhole31 (er : R ≃ₐ[k] Hyp A.potential) : Coh R :=
  (Source.presentation A er).entryCok (Z2.fold (point A.normalized.chart.hb))
local notation "Eₚ" => (frozenPrintedRetEntryPart31 e)
local notation "E₀" => (frozenPrintedRetEntryWhole31 e)
set_option maxHeartbeats 750000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

omit [IsLocalRing R] in
theorem frozenPrintedEntryRet_conjugationR31 :
    ((Source.presentation A e).isoCok Pₚ).symm.toLinearMap.comp
      (((Source.presentation A e).onLiteralClosedCoker31 (frozenPrintedEntryRet31 A)).comp
        ((Source.presentation A e).isoCok K₀).toLinearMap) =
      frozenPrintedP0RetR31 e := by
  rw [← frozenPrintedEntryRet_natural31 e]
  apply LinearMap.ext
  intro x
  exact ((Source.presentation A e).isoCok Pₚ).symm_apply_apply (frozenPrintedP0RetR31 e x)

abbrev frozenPrintedEntryReadRetS31 :
    U.singular.model.dg.Hom (U.singular.coh.atModule C₀) (U.singular.coh.atModule Cₚ) 0 :=
  U.singular.model.dg.comp (zero_add (0 : ℤ))
    (U.singular.coh.fromMap (M := Eₚ) (N := Cₚ) ((Source.presentation A e).isoCok Pₚ).symm.toLinearMap)
    (U.singular.model.dg.comp (zero_add (0 : ℤ))
      (literalCokerHZero31 U (Table.degreeZero (frozenPrintedEntryRet31 A)))
      (U.singular.coh.fromMap (M := C₀) (N := E₀) ((Source.presentation A e).isoCok K₀).toLinearMap))

theorem frozenPrintedEntryReadRetS31_class (nz : A.potential ≠ 0) :
    frozenPrintedEntryReadRetS31 U = frozenPrintedP0RetS31 U := by
  unfold frozenPrintedEntryReadRetS31
  rw [literalCokerHZero_cls31 U nz]
  let s := Source.presentation A e
  have h := (U.singular.coh.mul (M := C₀) (N := E₀) (T := Eₚ)
    (s.isoCok K₀).toLinearMap (s.onLiteralClosedCoker31 (frozenPrintedEntryRet31 A))).symm
  refine (congrArg (fun x => U.singular.model.dg.comp (zero_add (0 : ℤ))
    (U.singular.coh.fromMap (M := Eₚ) (N := Cₚ) (s.isoCok Pₚ).symm.toLinearMap) x) h).trans ?_
  refine (U.singular.coh.mul (M := C₀) (N := Eₚ) (T := Cₚ) _
    (s.isoCok Pₚ).symm.toLinearMap).symm.trans ?_
  exact congrArg (U.singular.coh.fromMap (M := C₀) (N := Cₚ)) (frozenPrintedEntryRet_conjugationR31 (e := e))

theorem frozenPrintedSameKLiteralRet_class31 (nz : A.potential ≠ 0) :
    Table.degreeZero (frozenPrintedSameKRetRight31 U nz) =
      U.singular.model.dg.comp (zero_add (0 : ℤ)) (frozenPrintedEntryReadRetS31 U)
        (Table.degreeZero (rawOriginalLiteralAlphaMatch31 U nz).g) := by
  let T := U.singular.model.dg
  let p := frozenPrintedSameKRetLeft31 U
  let a := rawOriginalLiteralAlphaMatch31 U nz
  have hp : Table.degreeZero p = frozenPrintedP0RetS31 U := cls_pick _
  exact (T.comp_cls (zero_add (0 : ℤ)) p a.g).symm.trans
    (congrArg (fun x => T.comp (zero_add (0 : ℤ)) x (Table.degreeZero a.g))
      (hp.trans (frozenPrintedEntryReadRetS31_class U nz).symm))

#print axioms frozenPrintedEntryRet_conjugationR31
#print axioms frozenPrintedEntryReadRetS31_class
#print axioms frozenPrintedSameKLiteralRet_class31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
