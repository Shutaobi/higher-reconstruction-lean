import HigherReconstruction.DiagonalBRTVOriginalFoldEntryEta31
import HigherReconstruction.DiagonalBRTVOriginalLiteralCokerHZero31

/-! Descend the absolute Fold-coker map into the original S on the
actual degree-zero Hom quotient. Well-definedness is read from the
checked literal-cokernel boundary vanishing through exactly the
entryMap used by the original model, not an abstract replacement. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open CategoryTheory
open FormalDiagonalHessian MvPowerSeries
open PointRecovery PointRecovery.Morita Characteristic.Upper
open HigherReconstruction.Periodic (Cat)
open Axis.MatrixBar.FirstJet
open DiagonalClasses (onH onH_cls pick cls_pick)
universe u v
set_option maxHeartbeats 750000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

namespace Fibre
variable {k I : Type u} [Field k] {F : P k I}
variable {X Y : (free F).Obj}

theorem foldEntryClosed_class_congr31 (x y : (free F).dg.ZMap X Y 0)
    (h : Table.degreeZero x = Table.degreeZero y) :
    Table.degreeZero (foldEntryClosed31 x.val x.property) =
      Table.degreeZero (foldEntryClosed31 y.val y.property) := by
  let q := (Z2.entryMap (algebraMap k (P k I)) F).arrow.f X Y
  have hq := congrArg (onH q 0) h
  exact ((onH_cls q x).symm.trans hq).trans (onH_cls q y)
#print axioms foldEntryClosed_class_congr31
end Fibre

namespace Source.Raw
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {J : Type v} [Fintype J] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {O : Type (u+1)} {L : Cat.{u} O} [Cat.Enriched k L] {Z : Cat.DG k L} {K : O}
variable {A : Split k I J} {e : R ≃ₐ[k] Hyp A.potential}
variable (U : Raw A e Z K)
local notation "s" => Source.presentation A e
local notation "𝒟" => (free A.normalized.potential).dg
variable {X Y : (free A.normalized.potential).Obj}

theorem originalFoldClosed_projection_congr31 (nz : A.potential ≠ 0)
    (x y : (𝒟).ZMap X Y 0) (h : Table.degreeZero x = Table.degreeZero y) :
    Fibre.originalFoldCokerArrow31 U.singular s x.val x.property =
      Fibre.originalFoldCokerArrow31 U.singular s y.val y.property := by
  have hh := U.literalClosed_projection_congr31 nz
    (Fibre.foldEntryClosed31 x.val x.property)
    (Fibre.foldEntryClosed31 y.val y.property)
    (Fibre.foldEntryClosed_class_congr31 x y h)
  have h' : Fibre.originalEntryCokerArrow31 U.singular s x.val x.property =
      Fibre.originalEntryCokerArrow31 U.singular s y.val y.property := hh
  let ex := Fibre.originalFoldEntryIso31 U.singular s X
  let ey := Fibre.originalFoldEntryIso31 U.singular s Y
  apply (cancel_mono ey.hom).mp
  calc
    _ = ex.hom ≫ Fibre.originalEntryCokerArrow31 U.singular s x.val x.property :=
      Fibre.originalFoldEntryIso_natural31 U.singular s x.val x.property
    _ = ex.hom ≫ Fibre.originalEntryCokerArrow31 U.singular s y.val y.property :=
      congrArg (fun z => ex.hom ≫ z) h'
    _ = _ := (Fibre.originalFoldEntryIso_natural31 U.singular s y.val y.property).symm

def originalFoldCokerOnH031 (c : (𝒟).Hom X Y 0) :
    Fibre.originalFoldCokerObj31 U.singular s X ⟶ Fibre.originalFoldCokerObj31 U.singular s Y :=
  let x := pick ((𝒟).hom X Y) 0 c
  Fibre.originalFoldCokerArrow31 U.singular s x.val x.property
  
theorem originalFoldCokerOnH031_cycle (nz : A.potential ≠ 0) (x : (𝒟).ZMap X Y 0) :
    originalFoldCokerOnH031 U (Table.degreeZero x) =
      Fibre.originalFoldCokerArrow31 U.singular s x.val x.property :=
  originalFoldClosed_projection_congr31 U nz
    (pick ((𝒟).hom X Y) 0 (Table.degreeZero x)) x (cls_pick (Table.degreeZero x))

#print axioms originalFoldClosed_projection_congr31
#print axioms originalFoldCokerOnH031
#print axioms originalFoldCokerOnH031_cycle
end Source.Raw
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
