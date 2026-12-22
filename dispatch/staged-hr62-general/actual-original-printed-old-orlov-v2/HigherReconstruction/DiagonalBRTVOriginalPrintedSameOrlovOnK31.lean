import HigherReconstruction.DiagonalBRTVOriginalPrintedSameOrlovCoker31
import HigherReconstruction.DiagonalBRTVFrozenPrintedSameKLiteralAlpha31
import HigherReconstruction.DiagonalBRTVFrozenPrintedSameKLiteralRet31

/-! Replace only the literal entry-cokernel arrow by its readback
through the same original Orlov inverse.  The old chosen alpha, its
inverse, and both frozen primitive coordinates remain unchanged. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita
open HigherReconstruction.Periodic (Cat)
open Axis.MatrixBar.FirstJet
universe u v
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {J : Type v} [Fintype J] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {O : Type (u+1)} {L : Cat.{u} O} [Cat.Enriched k L] {Z : Cat.DG k L} {K : O}
variable {A : Split k I J} {e : R ≃ₐ[k] Hyp A.potential}
variable (U : Raw A e Z K) (nz : A.potential ≠ 0)
set_option maxRecDepth 4700

local notation "P₀" => frozenPrintedOrlovPartObj31 A
local notation "W₀" => frozenPrintedOrlovWholeObj31 A

private theorem by_coordinate31 {D : Type*} [Category D] {X Y Z : D}
    (a : X ≅ Y) {u : X ⟶ Z} {v : Y ⟶ Z} (h : u = a.hom ≫ v) :
    a.inv ≫ u = v := by
  rw [h, ← CategoryTheory.Category.assoc, a.inv_hom_id, CategoryTheory.Category.id_comp]

def frozenPrintedOldOrlovIncEntry31 (N : OriginalOrlovEntryNormalization31 U nz) :
    (originalLiteralProjectionFunctor31 U nz).obj P₀ ⟶ (originalLiteralProjectionFunctor31 U nz).obj W₀ :=
  let j := originalOrlovLiteralCokerIso31 U nz N
  let F := originalOrlovLiteralInverseH031 U nz
  (j.app P₀).inv ≫ (F.map (frozenPrintedOrlovLiteralInc31 A) ≫ (j.app W₀).hom)

def frozenPrintedOldOrlovRetEntry31 (N : OriginalOrlovEntryNormalization31 U nz) :
    (originalLiteralProjectionFunctor31 U nz).obj W₀ ⟶ (originalLiteralProjectionFunctor31 U nz).obj P₀ :=
  let j := originalOrlovLiteralCokerIso31 U nz N
  let F := originalOrlovLiteralInverseH031 U nz
  (j.app W₀).inv ≫ (F.map (frozenPrintedOrlovLiteralRet31 A) ≫ (j.app P₀).hom)

theorem frozenPrintedOldOrlovIncEntry_read31 (N : OriginalOrlovEntryNormalization31 U nz) :
    frozenPrintedOldOrlovIncEntry31 U nz N =
      literalCokerHZero31 U (Q:=frozenPrintedPartLabel31 A) (T:=frozenPrintedWholeLabel31 A)
        (Table.degreeZero (frozenPrintedEntryInc31 A)) :=
  by_coordinate31 ((originalOrlovLiteralCokerIso31 U nz N).app P₀) (frozenPrintedSameOrlov_inc31 U nz N)

theorem frozenPrintedOldOrlovRetEntry_read31 (N : OriginalOrlovEntryNormalization31 U nz) :
    frozenPrintedOldOrlovRetEntry31 U nz N =
      literalCokerHZero31 U (Q:=frozenPrintedWholeLabel31 A) (T:=frozenPrintedPartLabel31 A)
        (Table.degreeZero (frozenPrintedEntryRet31 A)) :=
  by_coordinate31 ((originalOrlovLiteralCokerIso31 U nz N).app W₀) (frozenPrintedSameOrlov_ret31 U nz N)

def frozenPrintedOldOrlovIncOnK31 (N : OriginalOrlovEntryNormalization31 U nz) :
    U.singular.model.dg.Hom (frozenPrintedSameKRight31 U false) (frozenPrintedSameKRight31 U true) 0 :=
  U.singular.model.dg.comp (zero_add (0 : ℤ)) (frozenPrintedEntryAlphaS31 U)
    (U.singular.model.dg.comp (zero_add (0 : ℤ))
      (frozenPrintedOldOrlovIncEntry31 U nz N) (frozenPrintedFoldEntryCompS31 U))

theorem frozenPrintedOldOrlovIncOnK_read31 (N : OriginalOrlovEntryNormalization31 U nz) :
    Table.degreeZero (frozenPrintedSameKIncRight31 U nz) = frozenPrintedOldOrlovIncOnK31 U nz N := by
  let H := originalLiteralProjectionFunctor31 U nz
  let D := U.singular.model.dg
  let g (z : H.obj P₀ ⟶ H.obj W₀) :=
    D.comp (zero_add (0 : ℤ)) (frozenPrintedEntryAlphaS31 U)
      (D.comp (zero_add (0 : ℤ)) z (frozenPrintedFoldEntryCompS31 U))
  exact (frozenPrintedSameKLiteralAlpha_class31 U nz).trans
    ((frozenPrintedLiteralAlphaChain_class31 U).trans
      (congrArg g (frozenPrintedOldOrlovIncEntry_read31 U nz N).symm))

private abbrev entryPartCoh31 (e : R ≃ₐ[k] Hyp A.potential) : Coh R :=
  (Source.presentation A e).entryCok (Z2.fold (frozenPrintedPrimitiveMF31 A))

private abbrev entryWholeCoh31 (e : R ≃ₐ[k] Hyp A.potential) : Coh R :=
  (Source.presentation A e).entryCok (Z2.fold (PointRecovery.point A.normalized.chart.hb))

private def frozenPrintedRetCokerCoordinates31
    (z : U.singular.model.dg.Hom (U.singular.coh.atModule (entryWholeCoh31 e))
      (U.singular.coh.atModule (entryPartCoh31 e)) 0) :
    U.singular.model.dg.Hom
      (U.singular.coh.atModule (rawFrozenPrintedWholeCoh31 e))
      (U.singular.coh.atModule (rawFrozenPrintedPartCoh31 e)) 0 :=
  let s := Source.presentation A e
  U.singular.model.dg.comp (zero_add (0 : ℤ))
    (U.singular.coh.fromMap (M:=entryPartCoh31 e) (N:=rawFrozenPrintedPartCoh31 e)
      (s.isoCok (frozenPrintedPrimitiveMF31 A)).symm.toLinearMap)
    (U.singular.model.dg.comp (zero_add (0 : ℤ)) z
      (U.singular.coh.fromMap (M:=rawFrozenPrintedWholeCoh31 e) (N:=entryWholeCoh31 e)
        (s.isoCok (PointRecovery.point A.normalized.chart.hb)).toLinearMap))

def frozenPrintedOldOrlovRetOnK31 (N : OriginalOrlovEntryNormalization31 U nz) :
    U.singular.model.dg.Hom (frozenPrintedSameKRight31 U true) (frozenPrintedSameKRight31 U false) 0 :=
  U.singular.model.dg.comp (zero_add (0 : ℤ))
    (frozenPrintedRetCokerCoordinates31 U (frozenPrintedOldOrlovRetEntry31 U nz N))
    (Table.degreeZero (rawOriginalLiteralAlphaMatch31 U nz).g)

theorem frozenPrintedOldOrlovRetOnK_read31 (N : OriginalOrlovEntryNormalization31 U nz) :
    Table.degreeZero (frozenPrintedSameKRetRight31 U nz) = frozenPrintedOldOrlovRetOnK31 U nz N := by
  let D := U.singular.model.dg
  let X := U.singular.coh.atModule (entryWholeCoh31 e)
  let Y := U.singular.coh.atModule (entryPartCoh31 e)
  let p : D.Hom X Y 0 :=
    literalCokerHZero31 U (Q:=frozenPrintedWholeLabel31 A) (T:=frozenPrintedPartLabel31 A)
      (Table.degreeZero (frozenPrintedEntryRet31 A))
  let p' : D.Hom X Y 0 := frozenPrintedOldOrlovRetEntry31 U nz N
  let g (z : D.Hom X Y 0) :=
    D.comp (zero_add (0 : ℤ)) (frozenPrintedRetCokerCoordinates31 U z)
      (Table.degreeZero (rawOriginalLiteralAlphaMatch31 U nz).g)
  have h : Table.degreeZero (frozenPrintedSameKRetRight31 U nz) = g p :=
    frozenPrintedSameKLiteralRet_class31 U nz
  have ep : p' = p := frozenPrintedOldOrlovRetEntry_read31 U nz N
  exact h.trans (congrArg g ep.symm)

theorem frozenPrintedOldOrlovProjectorOnK_read31 (N : OriginalOrlovEntryNormalization31 U nz) :
    Table.degreeZero (U.singular.model.dg.zcomp (zero_add (0 : ℤ))
      (frozenPrintedSameKIncRight31 U nz) (frozenPrintedSameKRetRight31 U nz)) =
    U.singular.model.dg.comp (zero_add (0 : ℤ))
      (frozenPrintedOldOrlovIncOnK31 U nz N) (frozenPrintedOldOrlovRetOnK31 U nz N) :=
  ((U.singular.model.dg).comp_cls (zero_add (0 : ℤ))
    (frozenPrintedSameKIncRight31 U nz) (frozenPrintedSameKRetRight31 U nz)).symm.trans
    (congrArg₂ ((U.singular.model.dg).comp (zero_add (0 : ℤ)))
      (frozenPrintedOldOrlovIncOnK_read31 U nz N) (frozenPrintedOldOrlovRetOnK_read31 U nz N))

#print axioms frozenPrintedOldOrlovIncEntry_read31
#print axioms frozenPrintedOldOrlovRetEntry_read31
#print axioms frozenPrintedOldOrlovIncOnK_read31
#print axioms frozenPrintedOldOrlovRetOnK_read31
#print axioms frozenPrintedOldOrlovProjectorOnK_read31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
