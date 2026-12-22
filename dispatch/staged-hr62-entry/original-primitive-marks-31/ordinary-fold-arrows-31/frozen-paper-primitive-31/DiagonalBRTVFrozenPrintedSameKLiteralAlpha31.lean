import HigherReconstruction.DiagonalBRTVFrozenPrintedP0EntryAlphaS31
import HigherReconstruction.DiagonalBRTVFrozenPrintedSameKProjectorRead31

/-! Join the literal Fold/entry realization to the same original S's
chosen PV mark. Its composed cochain and the selected stitch inclusion
have the same class, with an actual degree-minus-one primitive of their
difference in that very Hom complex. -/

noncomputable section
universe u v
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open FormalDiagonalHessian MvPowerSeries DiagonalEnriched
open HigherReconstruction.Periodic (Cat)
open PointRecovery PointRecovery.Morita
open Axis.MatrixBar.FirstJet
open DiagonalClasses (cls cls_eq cls_pick pick)
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {D : Type v} [Fintype D] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {O : Type (u+1)} {L : Cat.{u} O} [Cat.Enriched k L] {Z : Cat.DG k L} {K : O}
variable {A : Split k I D} {e : R ≃ₐ[k] Hyp A.potential} (U : Raw A e Z K)
set_option maxHeartbeats 750000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

abbrev frozenPrintedLiteralAlphaSClass31 :
    U.singular.model.dg.Hom (frozenPrintedSameKRight31 U false) (frozenPrintedSameKRight31 U true) 0 :=
  U.singular.model.dg.comp (zero_add (0 : ℤ)) (frozenPrintedEntryAlphaS31 U)
    (U.singular.model.dg.comp (zero_add (0 : ℤ))
      (literalCokerHZero31 U (Table.degreeZero (frozenPrintedEntryInc31 A)))
      (frozenPrintedFoldEntryCompS31 U))

def frozenPrintedLiteralAlphaChain31 :
    U.singular.model.dg.ZMap (frozenPrintedSameKRight31 U false) (frozenPrintedSameKRight31 U true) 0 :=
  let T := U.singular.model.dg
  T.zcomp (zero_add (0 : ℤ)) (pick _ 0 (frozenPrintedEntryAlphaS31 U))
    (T.zcomp (zero_add (0 : ℤ))
      (pick _ 0 (literalCokerHZero31 U (Table.degreeZero (frozenPrintedEntryInc31 A))))
      (pick _ 0 (frozenPrintedFoldEntryCompS31 U)))

theorem frozenPrintedLiteralAlphaChain_class31 :
    Table.degreeZero (frozenPrintedLiteralAlphaChain31 U) = frozenPrintedLiteralAlphaSClass31 U := by
  let T := U.singular.model.dg
  let a := pick _ 0 (frozenPrintedEntryAlphaS31 U)
  let i := pick _ 0 (literalCokerHZero31 U (Table.degreeZero (frozenPrintedEntryInc31 A)))
  let s := pick _ 0 (frozenPrintedFoldEntryCompS31 U)
  let e₀ := zero_add (0 : ℤ)
  have ha : Table.degreeZero a = frozenPrintedEntryAlphaS31 U := cls_pick _
  have hi : Table.degreeZero i =
      literalCokerHZero31 U (Table.degreeZero (frozenPrintedEntryInc31 A)) := cls_pick _
  have hs : Table.degreeZero s = frozenPrintedFoldEntryCompS31 U := cls_pick _
  exact (T.comp_cls e₀ a (T.zcomp e₀ i s)).symm.trans
    (congrArg₂ (T.comp e₀) ha ((T.comp_cls e₀ i s).symm.trans (congrArg₂ (T.comp e₀) hi hs)))

theorem frozenPrintedSameKLiteralAlpha_class31 (nz : A.potential ≠ 0) :
    Table.degreeZero (frozenPrintedSameKIncRight31 U nz) =
      Table.degreeZero (frozenPrintedLiteralAlphaChain31 U) :=
  (frozenPrintedSameKIncRight_class31 U nz).trans ((frozenPrintedP0AlphaClass31 U nz).symm.trans
    ((frozenPrintedEntryAlphaIncS31 U nz).symm.trans (frozenPrintedLiteralAlphaChain_class31 U).symm))

theorem frozenPrintedSameKLiteralAlpha_boundary31 (nz : A.potential ≠ 0) :
    ∃ h : (U.singular.model.dg.hom
        (frozenPrintedSameKRight31 U false) (frozenPrintedSameKRight31 U true)).X (-1),
      (U.singular.model.dg.hom
        (frozenPrintedSameKRight31 U false) (frozenPrintedSameKRight31 U true)).d (-1) h =
      (frozenPrintedSameKIncRight31 U nz).val - (frozenPrintedLiteralAlphaChain31 U).val :=
  (boundary_at (D := U.singular.model.dg.hom
    (frozenPrintedSameKRight31 U false) (frozenPrintedSameKRight31 U true)) (n := (-1 : ℤ)) _).mp
    ((cls_eq _ _).mp (frozenPrintedSameKLiteralAlpha_class31 U nz))

#print axioms frozenPrintedLiteralAlphaChain31
#print axioms frozenPrintedLiteralAlphaChain_class31
#print axioms frozenPrintedSameKLiteralAlpha_class31
#print axioms frozenPrintedSameKLiteralAlpha_boundary31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
