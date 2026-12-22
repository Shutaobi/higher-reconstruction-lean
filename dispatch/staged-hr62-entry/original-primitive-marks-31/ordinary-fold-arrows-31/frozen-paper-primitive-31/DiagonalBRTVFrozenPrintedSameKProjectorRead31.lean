import HigherReconstruction.DiagonalBRTVFrozenPrintedSameKClosed31

/-! The chosen same-K stitch carries the literal printed projector by
conjugation with the exact PV match. The chosen residue inclusion
represents the original ordinary α∘i, not an unspecified class. -/

noncomputable section
universe u v
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open FormalDiagonalHessian MvPowerSeries DiagonalEnriched
open HigherReconstruction.Periodic (Cat)
open PointRecovery PointRecovery.Morita
open Axis.MatrixBar.FirstJet
open DiagonalClasses (cls cls_eq cls_pick onH onH_cls onH_bij)
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {D : Type v} [Fintype D] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {O : Type (u+1)} {L : Cat.{u} O} [Cat.Enriched k L] {Z : Cat.DG k L} {K : O}
variable {A : Split k I D} {e : R ≃ₐ[k] Hyp A.potential} (U : Raw A e Z K)
set_option maxHeartbeats 750000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000


local notation "Cₚ" => (rawFrozenPrintedPartCoh31 e)
local notation "C₀" => (rawFrozenPrintedWholeCoh31 e)

theorem frozenPrintedSameKIncRight_class31 (nz : A.potential ≠ 0) :
    Table.degreeZero (frozenPrintedSameKIncRight31 U nz) =
      U.singular.coh.fromMap (M := Cₚ) (N := Coh.residue R)
        (((Source.presentation A e).comparison A.normalized.chart.h A.normalized.chart.hb).comp
          (frozenPrintedP0IncR31 e)) := by
  let T := U.singular.model.dg
  let a := rawOriginalLiteralAlphaMatch31 U nz
  let i := frozenPrintedSameKIncLeft31 U
  have hi : Table.degreeZero i = frozenPrintedP0IncS31 U := cls_pick _
  exact ((T.comp_cls (zero_add (0 : ℤ)) a.f i).symm.trans
      (congrArg (T.comp (zero_add (0 : ℤ)) (Table.degreeZero a.f)) hi)).trans
    (frozenPrintedP0AlphaClass31 U nz)

theorem frozenPrintedSameKProjectorLeft_class31 :
    Table.degreeZero (U.singular.model.dg.zcomp (zero_add (0 : ℤ))
      (frozenPrintedSameKIncLeft31 U) (frozenPrintedSameKRetLeft31 U)) =
      U.singular.coh.fromMap (M := C₀) (N := C₀) (frozenPrintedP0ProjR31 e) := by
  let T := U.singular.model.dg
  let i := frozenPrintedSameKIncLeft31 U
  let p := frozenPrintedSameKRetLeft31 U
  have hi : Table.degreeZero i = frozenPrintedP0IncS31 U := cls_pick _
  have hp : Table.degreeZero p = frozenPrintedP0RetS31 U := cls_pick _
  exact ((T.comp_cls (zero_add (0 : ℤ)) i p).symm.trans
    (congrArg₂ (T.comp (zero_add (0 : ℤ))) hi hp)).trans (frozenPrintedP0ProjS31 U)

theorem frozenPrintedSameKProjectorConj31 (nz : A.potential ≠ 0) :
    Table.degreeZero (U.singular.model.dg.zcomp (zero_add (0 : ℤ))
      (frozenPrintedSameKIncRight31 U nz) (frozenPrintedSameKRetRight31 U nz)) =
      U.singular.model.dg.comp (zero_add (0 : ℤ))
        (U.singular.model.dg.comp (zero_add (0 : ℤ))
          (Table.degreeZero (rawOriginalLiteralAlphaMatch31 U nz).f)
          (U.singular.coh.fromMap (M := C₀) (N := C₀) (frozenPrintedP0ProjR31 e)))
        (Table.degreeZero (rawOriginalLiteralAlphaMatch31 U nz).g) := by
  let T := U.singular.model.dg
  let a := rawOriginalLiteralAlphaMatch31 U nz
  let i := frozenPrintedSameKIncLeft31 U
  let p := frozenPrintedSameKRetLeft31 U
  let x := frozenPrintedSameKIncRight31 U nz
  let y := frozenPrintedSameKRetRight31 U nz
  let e₀ := zero_add (0 : ℤ)
  let af := Table.degreeZero a.f
  let ag := Table.degreeZero a.g
  let ih := Table.degreeZero i
  let ph := Table.degreeZero p
  have hx : Table.degreeZero x = T.comp e₀ af ih := (T.comp_cls e₀ a.f i).symm
  have hy : Table.degreeZero y = T.comp e₀ ph ag := (T.comp_cls e₀ p a.g).symm
  have hq : T.comp e₀ ih ph = U.singular.coh.fromMap (M := C₀) (N := C₀) (frozenPrintedP0ProjR31 e) :=
    (T.comp_cls e₀ i p).trans (frozenPrintedSameKProjectorLeft_class31 U)
  calc
    _ = T.comp e₀ (T.comp e₀ af ih) (T.comp e₀ ph ag) :=
      (T.comp_cls e₀ x y).symm.trans (congrArg₂ (T.comp e₀) hx hy)
    _ = T.comp e₀ (T.comp e₀ (T.comp e₀ af ih) ph) ag :=
      (T.reassocH e₀ e₀ e₀ e₀ (T.comp e₀ af ih) ph ag).symm
    _ = T.comp e₀ (T.comp e₀ af (T.comp e₀ ih ph)) ag :=
      congrArg (fun z => T.comp e₀ z ag) (T.reassocH e₀ e₀ e₀ e₀ af ih ph)
    _ = _ := congrArg (fun z => T.comp e₀ (T.comp e₀ af z) ag) hq

#print axioms frozenPrintedSameKIncRight_class31
#print axioms frozenPrintedSameKProjectorLeft_class31
#print axioms frozenPrintedSameKProjectorConj31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
