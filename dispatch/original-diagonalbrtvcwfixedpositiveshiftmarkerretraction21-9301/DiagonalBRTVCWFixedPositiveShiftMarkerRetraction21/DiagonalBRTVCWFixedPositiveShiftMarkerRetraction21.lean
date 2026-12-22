import HigherReconstruction.DiagonalBRTVLiteralFixedStableRowsActualThetaConnectingPositiveSmall21
import HigherReconstruction.DiagonalBRTVNativeWordShifts31
import HigherReconstruction.DiagonalBRTVTableHomLiftGradedOps31

/-! The literal CW shift-in word gives the one-sided inverse needed to
recover the positive source projection from the fixed degree-one marker.
This is the inverse of the same 9247/9258 marker, not an unspecified
witness of Table.Shift or a different source shift. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita
open BoundedCoh BoundedQuotient SYStalk.OmegaCup31
open DiagonalClasses (cls onH)
open TableHomLift31 (liftTable liftHGradeEquiv31 liftHGrade_comp31 liftHGrade_ident31)
universe u v w

private theorem smallShiftLeftInvOfLift21 {k : Type u} [Field k] {O : Type w}
    (L : Table.{u,v,w} k O) {A Y : O}
    (a : (liftTable L).Hom Y A 1) (b : (liftTable L).Hom A Y (-1))
    (h : (liftTable L).comp (neg_add_cancel (1:ℤ)) b a = (liftTable L).ident Y) :
    let u := (liftHGradeEquiv31 (L.hom Y A) 1).symm a
    let v := (liftHGradeEquiv31 (L.hom A Y) (-1)).symm b
    L.comp (neg_add_cancel (1:ℤ)) v u = L.ident Y := by
  let M := liftTable L
  let Eu := liftHGradeEquiv31 (L.hom Y A) 1
  let Ev := liftHGradeEquiv31 (L.hom A Y) (-1)
  let E := liftHGradeEquiv31 (L.hom Y Y) 0
  let u := Eu.symm a
  let v := Ev.symm b
  apply E.injective
  calc
    _ = M.comp (neg_add_cancel (1:ℤ)) (Ev v) (Eu u) :=
      liftHGrade_comp31 L (neg_add_cancel (1:ℤ)) v u
    _ = M.comp (neg_add_cancel (1:ℤ)) b (Eu u) :=
      congrArg (fun x : M.Hom A Y (-1) => M.comp (neg_add_cancel (1:ℤ)) x (Eu u))
        (Ev.apply_symm_apply b)
    _ = M.comp (neg_add_cancel (1:ℤ)) b a :=
      congrArg (fun x : M.Hom Y A 1 => M.comp (neg_add_cancel (1:ℤ)) b x)
        (Eu.apply_symm_apply a)
    _ = M.ident Y := h
    _ = _ := (liftHGrade_ident31 L Y).symm

variable (k : Type u) {R I : Type u} [CommRing R] [IsLocalRing R]
  [Field k] [Fintype I] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) (hCW : CW93PublishedFiniteStatement31 k R)

local notation "KP" => nativePerfectK31 R
local notation "WW" => nativeWordTable31 k KP
local notation "SY" => actualSYTable31 k (R:=R)
local notation "SYup" => liftTable (actualSYTable31 k (R:=R))
local notation "CWa" => nativeWordActualSYArrow_on_fibre_of_publishedCW93_31 (k:=k) s hCW

private def fixedCWShiftInWordCycle21 (A : BoundedCoh R) :
    (WW).ZMap A (nativeShift31 A 1) (-1) :=
  ⟨zeroWord k KP (nativeShiftIn31 A 1), LinearMap.mem_ker.mpr (by
    change wordD31 k KP (-1) (zeroWord k KP (nativeShiftIn31 A 1)) = 0
    rw [zeroWord31_d, nativeShiftIn31_closed]
    exact zeroWord31_zero k KP)⟩

private def fixedCWShiftOutWordCycleSame21 (A : BoundedCoh R) :
    (WW).ZMap (nativeShift31 A 1) A 1 :=
  ⟨zeroWord k KP (nativeShiftOut31 A 1), LinearMap.mem_ker.mpr (by
    change wordD31 k KP 1 (zeroWord k KP (nativeShiftOut31 A 1)) = 0
    rw [zeroWord31_d, nativeShiftOut31_closed]
    exact zeroWord31_zero k KP)⟩

omit [IsLocalRing R] in
private theorem fixedCWShiftIn_after_OutWordClass21 (A : BoundedCoh R) :
    let Y := nativeShift31 A 1
    let v : (WW).Hom A Y (-1) := cls ((WW).hom A Y) (-1) (fixedCWShiftInWordCycle21 k A)
    let u : (WW).Hom Y A 1 := cls ((WW).hom Y A) 1 (fixedCWShiftOutWordCycleSame21 k A)
    (WW).comp (neg_add_cancel (1:ℤ)) v u = (WW).ident Y := by
  let Y := nativeShift31 A 1
  let v : (WW).ZMap A Y (-1) := fixedCWShiftInWordCycle21 k A
  let u : (WW).ZMap Y A 1 := fixedCWShiftOutWordCycleSame21 k A
  have h : (WW).m (neg_add_cancel (1:ℤ)) v.val u.val = (WW).id Y := by
    change (WW).m (neg_add_cancel (1:ℤ)) (zeroWord k KP (nativeShiftIn31 A 1))
      (zeroWord k KP (nativeShiftOut31 A 1)) = zeroWord k KP (idHom Y)
    rw [nativeWord_m_zeroWords31]
    exact congrArg (zeroWord k KP) (nativeShiftIn_after_Out31 A 1)
  exact ((WW).comp_cls (neg_add_cancel (1:ℤ)) v u).trans
    (congrArg (cls ((WW).hom Y Y) 0) (Subtype.ext h))

def actualCWFixedPositiveShiftRetractionLift21 (A : BoundedCoh R) :
    (SYup).Hom A (nativeShift31 A 1) (-1) :=
  let Y := nativeShift31 A 1
  onH ((CWa).f A Y) (-1) (cls ((WW).hom A Y) (-1) (fixedCWShiftInWordCycle21 k A))

theorem actualCWFixedPositiveShiftRetraction_leftLift21 (A : BoundedCoh R) :
    let Y := nativeShift31 A 1
    let v : (SYup).Hom A Y (-1) := actualCWFixedPositiveShiftRetractionLift21 k s hCW A
    let u : (SYup).Hom Y A 1 := actualCWFixedPositiveShiftMarkerLift21 k s hCW A
    (SYup).comp (neg_add_cancel (1:ℤ)) v u = (SYup).ident Y := by
  let Y := nativeShift31 A 1
  let v : (WW).Hom A Y (-1) := cls ((WW).hom A Y) (-1) (fixedCWShiftInWordCycle21 k A)
  let u : (WW).Hom Y A 1 := cls ((WW).hom Y A) 1 (fixedCWShiftOutWordCycleSame21 k A)
  let E := onH ((CWa).f Y Y) 0
  have h : (WW).comp (neg_add_cancel (1:ℤ)) v u = (WW).ident Y :=
    fixedCWShiftIn_after_OutWordClass21 k A
  exact ((CWa).composition (neg_add_cancel (1:ℤ)) v u).symm.trans
    ((congrArg E h).trans ((CWa).identity Y))

def actualCWFixedPositiveShiftRetractionSmall21 (A : BoundedCoh R) :
    (SY).Hom A (nativeShift31 A 1) (-1) :=
  (liftHGradeEquiv31 ((SY).hom A (nativeShift31 A 1)) (-1)).symm
    (actualCWFixedPositiveShiftRetractionLift21 k s hCW A)

theorem actualCWFixedPositiveShiftRetraction_leftSmall21 (A : BoundedCoh R) :
    let Y := nativeShift31 A 1
    let v : (SY).Hom A Y (-1) := actualCWFixedPositiveShiftRetractionSmall21 k s hCW A
    let u : (SY).Hom Y A 1 := actualCWFixedPositiveShiftMarkerSmall21 k s hCW A
    (SY).comp (neg_add_cancel (1:ℤ)) v u = (SY).ident Y :=
  smallShiftLeftInvOfLift21 (SY) (actualCWFixedPositiveShiftMarkerLift21 k s hCW A)
    (actualCWFixedPositiveShiftRetractionLift21 k s hCW A)
    (actualCWFixedPositiveShiftRetraction_leftLift21 k s hCW A)

#print axioms actualCWFixedPositiveShiftRetractionSmall21
#print axioms actualCWFixedPositiveShiftRetraction_leftLift21
#print axioms actualCWFixedPositiveShiftRetraction_leftSmall21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
